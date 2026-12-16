import FO2PO.GuardedTableauGrow

/-! A unary work count after the input controls repeated register growth.
Each round marks one pending cell and consumes two padding cells. On
completion the count and its delimiters are erased back to blank padding. -/
namespace FO2PO.Guarded.Alternation.TableauMachine

open FO2PO.Statements
open FO2PO.Statements.TableauRegisterTape
open TableauFrame

private abbrev C := Cell 4
private abbrev R := @AlphabetTape.pointRight 4
private abbrev L := @AlphabetTape.pointLeft 4

def workCount (gap used pending : Nat) (padding : List C) : List C :=
  List.replicate gap 0 ++ 3 :: (List.replicate used 2 ++ List.replicate pending 1 ++ 4 :: padding)

private def returned (used pending : Nat) (padding : List C) : List C :=
  match pending with
  | 0 => List.replicate (used + 2) 0 ++ padding
  | n + 1 => workCount 0 (used + 1) n padding

private def rewindGap (more : Bool) : Fin 14 := if more then 6 else 7
private def rewindInput (more : Bool) : Fin 14 := if more then 8 else 9
private def rewindAddress (more : Bool) : Fin 14 := if more then 10 else 11
private def finished (more : Bool) : Fin 14 := if more then 12 else 13

def takeWork : AlphabetMachine 4 where
  states := 14
  start := 0
  transition q a := match q.val with
    | 0 => if a = 4 then .step 1 a .right else .step 0 a .right
    | 1 => if a = 4 then .step 2 a .right else .step 1 a .right
    | 2 => if a = 3 then .step 3 a .right else .step 2 a .right
    | 3 => if a = 2 then .step 3 a .right else
      if a = 1 then .step 4 2 .left else .step 5 0 .left
    | 4 => if a = 3 then .step 6 a .left else .step 4 a .left
    | 5 => if a = 3 then .step 7 0 .left else .step 5 0 .left
    | 6 => if a = 4 then .step 8 a .left else .step 6 a .left
    | 7 => if a = 4 then .step 9 a .left else .step 7 a .left
    | 8 => if a = 4 then .step 10 a .left else if a = 3 then .step 12 a .right else .step 8 a .left
    | 9 => if a = 4 then .step 11 a .left else if a = 3 then .step 13 a .right else .step 9 a .left
    | 10 => if a = 3 then .step 12 a .right else .step 10 a .left
    | 11 => if a = 3 then .step 13 a .right else .step 11 a .left
    | 12 => .halt true
    | _ => .halt false

private def beforeCount (left : List C) (address input : Word) (gap : Nat) : List C :=
  List.replicate gap 0 ++ 4 :: (cells input.reverse ++ 4 :: (cells address.reverse ++ 3 :: left))

private theorem reach_count (left padding : List C) (address input : Word) (gap used pending : Nat) :
    let tail := List.replicate used (2 : C) ++ List.replicate pending 1 ++ 4 :: padding
    ∃ steps, takeWork.Steps steps takeWork.start (layout left address (inputTail 0 input (workCount gap used pending padding)))
      (3 : Fin 14) (R (3 :: beforeCount left address input gap) tail) := by
  let tail := List.replicate used (2 : C) ++ List.replicate pending 1 ++ 4 :: padding
  let gapCells := List.replicate gap (0 : C)
  let leftAddress := cells address.reverse ++ 3 :: left
  let leftInput := cells input.reverse ++ 4 :: leftAddress
  let beforeInput := cells input ++ 4 :: (gapCells ++ 3 :: tail)
  have addr := takeWork.sweepRight (0 : Fin 14) id (cells address) (3 :: left) (4 :: beforeInput) (by
    intro a mem
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
    cases b <;> rfl)
  have scan : takeWork.Steps address.length (0 : Fin 14)
      (layout left address (inputTail 0 input (workCount gap used pending padding)))
      (0 : Fin 14) (R leftAddress (4 :: beforeInput)) := by
    simpa only [layout, inputTail, workCount, tail, gapCells, beforeInput, leftAddress, cells,
      List.replicate_zero, List.nil_append, List.length_map, List.map_reverse, List.map_id_fun, id_eq] using addr
  have startInput := AlphabetMachine.Steps.one (M := takeWork) (t := R leftAddress (4 :: beforeInput))
    (show takeWork.transition (0 : Fin 14) 4 = .step (1 : Fin 14) 4 .right from rfl)
  have reading := takeWork.sweepRight (1 : Fin 14) id (cells input) (4 :: leftAddress) (4 :: (gapCells ++ 3 :: tail)) (by
    intro a mem
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
    cases b <;> rfl)
  have read : takeWork.Steps input.length (1 : Fin 14) (R (4 :: leftAddress) beforeInput)
      (1 : Fin 14) (R leftInput (4 :: (gapCells ++ 3 :: tail))) := by
    simpa only [leftInput, beforeInput, cells, List.length_map, List.map_reverse, List.map_id_fun, id_eq] using reading
  have startGap := AlphabetMachine.Steps.one (M := takeWork) (t := R leftInput (4 :: (gapCells ++ 3 :: tail)))
    (show takeWork.transition (1 : Fin 14) 4 = .step (2 : Fin 14) 4 .right from rfl)
  have passing := takeWork.sweepRight (2 : Fin 14) id gapCells (4 :: leftInput) (3 :: tail) (by
    intro a mem
    obtain rfl := List.eq_of_mem_replicate mem
    rfl)
  have pass : takeWork.Steps gap (2 : Fin 14) (R (4 :: leftInput) (gapCells ++ 3 :: tail))
      (2 : Fin 14) (R (beforeCount left address input gap) (3 :: tail)) := by
    simpa only [gapCells, leftInput, leftAddress, beforeCount, List.length_replicate, List.reverse_replicate,
      List.map_id_fun, id_eq] using passing
  have enter := AlphabetMachine.Steps.one (M := takeWork) (t := R (beforeCount left address input gap) (3 :: tail))
    (show takeWork.transition (2 : Fin 14) 3 = .step (3 : Fin 14) 3 .right from rfl)
  exact ⟨_, ((((scan.trans startInput).trans read).trans startGap).trans pass).trans enter⟩

private theorem use_count (left padding : List C) (used pending : Nat) :
    ∃ steps, takeWork.Steps steps (3 : Fin 14)
      (R (3 :: left) (List.replicate used 2 ++ List.replicate pending 1 ++ 4 :: padding))
      (rewindGap (decide (0 < pending))) (L left (returned used pending padding)) := by
  let marked := List.replicate used (2 : C)
  let active := List.replicate pending (1 : C) ++ 4 :: padding
  have scan := takeWork.sweepRight (3 : Fin 14) id marked (3 :: left) active (by
    intro a mem
    obtain rfl := List.eq_of_mem_replicate mem
    rfl)
  have prefixScan : takeWork.Steps used (3 : Fin 14) (R (3 :: left) (marked ++ active))
      (3 : Fin 14) (R (marked ++ 3 :: left) active) := by
    simpa only [marked, List.length_replicate, List.reverse_replicate, List.map_id_fun, id_eq] using scan
  cases pending with
  | zero =>
    have write := AlphabetMachine.Steps.one (M := takeWork) (t := R (marked ++ 3 :: left) (4 :: padding))
      (show takeWork.transition (3 : Fin 14) 4 = .step (5 : Fin 14) 0 .left from rfl)
    have erase := takeWork.sweepLeft (5 : Fin 14) (fun _ => 0) marked (3 :: left) (0 :: padding) (by
      intro a mem
      obtain rfl := List.eq_of_mem_replicate mem
      rfl)
    have erased : takeWork.Steps used (5 : Fin 14) (L (marked ++ 3 :: left) (0 :: padding))
        (5 : Fin 14) (L (3 :: left) (List.replicate used 0 ++ 0 :: padding)) := by
      simpa only [marked, List.length_replicate, List.reverse_replicate, List.map_replicate] using erase
    have exit : takeWork.Steps 1 (5 : Fin 14) (L (3 :: left) (List.replicate used 0 ++ 0 :: padding))
        (rewindGap false) (L left (returned used 0 padding)) := by
      have last := AlphabetMachine.Steps.one (M := takeWork)
        (t := L (3 :: left) (List.replicate used 0 ++ 0 :: padding))
        (show takeWork.transition (5 : Fin 14) 3 = .step (rewindGap false) 0 .left from rfl)
      rw [returned, List.replicate_succ, List.replicate_succ' (n := used)]
      simpa only [List.cons_append, List.append_assoc, List.singleton_append, List.nil_append,
        AlphabetTape.pointLeft, AlphabetTape.move, AlphabetTape.readSide] using last
    refine ⟨used + 1 + used + 1, ?_⟩
    simpa only [marked, active, List.replicate_zero, List.append_assoc, List.nil_append,
      Nat.lt_irrefl, decide_false] using
      ((prefixScan.trans write).trans erased).trans exit
  | succ pending =>
    let rest := List.replicate pending (1 : C) ++ 4 :: padding
    have write := AlphabetMachine.Steps.one (M := takeWork) (t := R (marked ++ 3 :: left) (1 :: rest))
      (show takeWork.transition (3 : Fin 14) 1 = .step (4 : Fin 14) 2 .left from rfl)
    have back := takeWork.sweepLeft (4 : Fin 14) id marked (3 :: left) (2 :: rest) (by
      intro a mem
      obtain rfl := List.eq_of_mem_replicate mem
      rfl)
    have back' : takeWork.Steps used (4 : Fin 14) (L (marked ++ 3 :: left) (2 :: rest))
        (4 : Fin 14) (L (3 :: left) (marked ++ 2 :: rest)) := by
      simpa only [marked, List.length_replicate, List.reverse_replicate, List.map_id_fun, id_eq] using back
    have exit : takeWork.Steps 1 (4 : Fin 14) (L (3 :: left) (marked ++ 2 :: rest))
        (rewindGap true) (L left (returned used (pending + 1) padding)) := by
      have last := AlphabetMachine.Steps.one (M := takeWork) (t := L (3 :: left) (marked ++ 2 :: rest))
        (show takeWork.transition (4 : Fin 14) 3 = .step (rewindGap true) 3 .left from rfl)
      simp only [returned, workCount, List.replicate_zero, List.nil_append, List.replicate_succ' (n := used),
        List.append_assoc, List.singleton_append]
      exact last
    refine ⟨used + 1 + used + 1, ?_⟩
    simpa only [marked, active, List.append_assoc, Nat.zero_lt_succ, decide_true] using
      ((prefixScan.trans write).trans back').trans exit

private theorem leave_count (left rest : List C) (address input : Word) (gap : Nat) (more : Bool) :
    takeWork.Steps (gap + 1 + input.length + 1 + address.length + 1) (rewindGap more) (L (beforeCount left address input gap) rest)
      (finished more) (layout left address (inputTail 0 input (List.replicate gap 0 ++ rest))) := by
  let padding := List.replicate gap (0 : C)
  let leftAddress := cells address.reverse ++ 3 :: left
  let leftInput := cells input.reverse ++ 4 :: leftAddress
  let afterGap := padding ++ rest
  let afterInput := cells input ++ 4 :: afterGap
  have gapScan := takeWork.sweepLeft (rewindGap more) id padding (4 :: leftInput) rest (by
    intro a mem
    obtain rfl := List.eq_of_mem_replicate mem
    cases more <;> rfl)
  have skip : takeWork.Steps gap (rewindGap more) (L (beforeCount left address input gap) rest)
      (rewindGap more) (L (4 :: leftInput) afterGap) := by
    simpa only [beforeCount, padding, leftInput, leftAddress, afterGap, List.length_replicate,
      List.reverse_replicate, List.map_id_fun, id_eq] using gapScan
  have atInput : takeWork.transition (rewindGap more) 4 = .step (rewindInput more) 4 .left := by cases more <;> rfl
  have toInput := AlphabetMachine.Steps.one (M := takeWork) (t := L (4 :: leftInput) afterGap) atInput
  have inputScan := takeWork.sweepLeft (rewindInput more) id (cells input.reverse) (4 :: leftAddress)
    (4 :: afterGap) (by
      intro a mem
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
      cases more <;> cases b <;> rfl)
  have passInput : takeWork.Steps input.length (rewindInput more) (L leftInput (4 :: afterGap))
      (rewindInput more) (L (4 :: leftAddress) afterInput) := by
    simpa only [leftInput, afterInput, cells, List.length_map, List.length_reverse, List.map_id_fun, id_eq,
      List.map_reverse, List.reverse_reverse] using inputScan
  have atRegister : takeWork.transition (rewindInput more) 4 = .step (rewindAddress more) 4 .left := by
    cases more <;> rfl
  have toRegister := AlphabetMachine.Steps.one (M := takeWork) (t := L (4 :: leftAddress) afterInput) atRegister
  have registerScan := takeWork.sweepLeft (rewindAddress more) id (cells address.reverse) (3 :: left)
    (4 :: afterInput) (by
      intro a mem
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
      cases more <;> cases b <;> rfl)
  have passRegister : takeWork.Steps address.length (rewindAddress more) (L leftAddress (4 :: afterInput))
      (rewindAddress more) (L (3 :: left) (cells address ++ 4 :: afterInput)) := by
    simpa only [leftAddress, cells, List.length_map, List.length_reverse, List.map_id_fun, id_eq,
      List.map_reverse, List.reverse_reverse] using registerScan
  have atHead : takeWork.transition (rewindAddress more) 3 = .step (finished more) 3 .right := by
    cases more <;> rfl
  have finish := AlphabetMachine.Steps.one (M := takeWork) (t := L (3 :: left) (cells address ++ 4 :: afterInput)) atHead
  exact ((((skip.trans toInput).trans passInput).trans toRegister).trans passRegister).trans finish

theorem take_work_run (left padding : List C) (time address input : Word) (gap used pending : Nat) :
    let f : Frame := ⟨left, time, address, input, workCount gap used pending padding⟩
    let out : Frame := ⟨left, time, address, input, List.replicate gap 0 ++ returned used pending padding⟩
    ∃ fuel, takeWork.runFrom fuel takeWork.start f.atAddress = some (decide (0 < pending), out.atAddress) := by
  let base := 4 :: cells time.reverse ++ 3 :: left
  obtain ⟨a, enter⟩ := reach_count base padding address input gap used pending
  obtain ⟨b, process⟩ := use_count (beforeCount base address input gap) padding used pending
  let more := decide (0 < pending)
  have exit := leave_count base (returned used pending padding) address input gap more
  have halt (head : C) : takeWork.transition (finished more) head = .halt more := by cases more <;> rfl
  exact ⟨_, ((enter.trans process).trans exit).runFrom (halt _) (Nat.le_refl _)⟩

/-- Enter the work-count scan with the head at the start of the one
delimited register immediately before the work count. -/
def takeAfterRegister : AlphabetMachine 4 := { takeWork with start := (1 : Fin 14) }

theorem take_after_register_run (left padding : List (Cell 4)) (w : Word) (used pending : Nat) :
    let rest := match pending with
      | 0 => List.replicate (used + 2) 0 ++ padding
      | n + 1 => workCount 0 (used + 1) n padding
    ∃ fuel, takeAfterRegister.runFrom fuel takeAfterRegister.start (layout left w (workCount 0 used pending padding)) =
      some (decide (0 < pending), layout left w rest) := by
  let prefixCells := cells w.reverse ++ 3 :: left
  let suffixCells := List.replicate used (2 : C) ++ List.replicate pending 1 ++ 4 :: padding
  let more := decide (0 < pending)
  let rest := returned used pending padding
  have scan := takeWork.sweepRight (1 : Fin 14) id (cells w) (3 :: left) (4 :: 3 :: suffixCells) (by
    intro a mem
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
    cases b <;> rfl)
  have first : takeWork.Steps w.length (1 : Fin 14) (layout left w (workCount 0 used pending padding))
      (1 : Fin 14) (R prefixCells (4 :: 3 :: suffixCells)) := by
    simpa only [prefixCells, suffixCells, layout, workCount, cells, List.replicate_zero, List.nil_append,
      List.map_reverse, List.map_id_fun, id_eq, List.length_map] using scan
  have delimiter := AlphabetMachine.Steps.one (M := takeWork)
    (t := R prefixCells (4 :: 3 :: suffixCells))
    (show takeWork.transition (1 : Fin 14) 4 = .step (2 : Fin 14) 4 .right from rfl)
  have enter := AlphabetMachine.Steps.one (M := takeWork) (t := R (4 :: prefixCells) (3 :: suffixCells))
    (show takeWork.transition (2 : Fin 14) 3 = .step (3 : Fin 14) 3 .right from rfl)
  obtain ⟨k, consumed⟩ := use_count (4 :: prefixCells) padding used pending
  have border : takeWork.transition (rewindGap more) 4 = .step (rewindInput more) 4 .left := by cases more <;> rfl
  have crossed := AlphabetMachine.Steps.one (M := takeWork) (t := L (4 :: prefixCells) rest) border
  have scanLeft := takeWork.sweepLeft (rewindInput more) id (cells w.reverse) (3 :: left)
    (4 :: rest) (by
      intro a mem
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
      cases more <;> cases b <;> rfl)
  have backward : takeWork.Steps w.length (rewindInput more) (L prefixCells (4 :: rest))
      (rewindInput more) (L (3 :: left) (cells w ++ 4 :: rest)) := by
    simpa only [prefixCells, cells, List.length_map, List.length_reverse, List.map_id_fun, id_eq,
      List.map_reverse, List.reverse_reverse] using scanLeft
  have atBegin : takeWork.transition (rewindInput more) 3 = .step (finished more) 3 .right := by cases more <;> rfl
  have stop := AlphabetMachine.Steps.one (M := takeWork) (t := L (3 :: left) (cells w ++ 4 :: rest)) atBegin
  have path := (((((first.trans delimiter).trans enter).trans consumed).trans crossed).trans backward).trans stop
  have halt (a : C) : takeWork.transition (finished more) a = .halt more := by cases more <;> rfl
  refine ⟨w.length + 1 + 1 + k + 1 + w.length + 1 + 1, ?_⟩
  exact (AlphabetMachine.runFrom_with_start takeWork (1 : Fin 14) _ (1 : Fin 14) _).trans
    (path.runFrom (halt _) (Nat.le_refl _))

def beforeWorkRegister (f : Frame) : List (Cell 4) :=
  beforeCount (4 :: cells f.time.reverse ++ 3 :: f.left) f.address f.input 0

theorem before_work_length (f : Frame) :
    (beforeWorkRegister f).length = f.left.length + f.time.length + f.address.length + f.input.length + 5 := by
  simp only [beforeWorkRegister, beforeCount, cells, List.length_map, List.length_reverse,
    List.length_append, List.length_cons, List.length_replicate]
  omega

def atWorkRegister (f : Frame) (w : Word) (padding : List (Cell 4)) : AlphabetTape 4 :=
  layout (beforeWorkRegister f) w padding

private def leftTwice : AlphabetMachine 4 where
  states := 3
  start := 0
  transition q a := match q.val with
    | 0 => .step 1 a .left
    | 1 => .step 2 a .left
    | _ => .halt true

def fromWorkRegister : AlphabetMachine 4 := leftTwice.link takeWork (fun _ => some (rewindGap true))

def fromWorkRegisterFuel (addressLength inputLength : Nat) : Nat := addressLength + inputLength + 7

theorem run_fromWorkRegister_bounded (f : Frame) (w : Word) (padding : List (Cell 4)) :
    fromWorkRegister.runFrom (fromWorkRegisterFuel f.address.length f.input.length)
      fromWorkRegister.start (atWorkRegister f w padding) =
      some (true, ({ f with right := 3 :: (cells w ++ 4 :: padding) } : Frame).atAddress) := by
  let base := 4 :: cells f.time.reverse ++ 3 :: f.left
  let previous := beforeCount base f.address f.input 0
  let countCells := 3 :: (cells w ++ 4 :: padding)
  have begin : leftTwice.transition leftTwice.start (atWorkRegister f w padding).head =
      .step (1 : Fin 3) (atWorkRegister f w padding).head .left := rfl
  have border : leftTwice.transition (1 : Fin 3) 3 = .step (2 : Fin 3) 3 .left := rfl
  have crossed : leftTwice.Steps 2 leftTwice.start (atWorkRegister f w padding) (2 : Fin 3)
      (L previous countCells) := by
    have moves := AlphabetMachine.Steps.step (M := leftTwice) begin (.step border (.refl _ _))
    cases h : cells w <;>
      simpa only [atWorkRegister, beforeWorkRegister, layout, base, previous, countCells, h, List.nil_append,
        List.cons_append, AlphabetTape.pointRight, AlphabetTape.pointLeft,
        AlphabetTape.move, AlphabetTape.readSide] using moves
  have first := crossed.runFrom (show leftTwice.transition (2 : Fin 3) _ = .halt true from rfl)
    (show 2 + 1 ≤ 3 by decide)
  have scan := leave_count base countCells f.address f.input 0 true
  have towardAddr := scan.runFrom (show takeWork.transition (finished true) _ = .halt true from rfl)
    (Nat.le_refl _)
  have joined := leftTwice.link_continue takeWork (fun _ => some (rewindGap true)) first rfl towardAddr
  have budget : 3 + (0 + 1 + f.input.length + 1 + f.address.length + 1 + 1) =
      fromWorkRegisterFuel f.address.length f.input.length := by unfold fromWorkRegisterFuel; omega
  rw [budget] at joined
  exact joined

theorem run_fromWorkRegister (f : Frame) (w : Word) (padding : List (Cell 4)) :
    ∃ fuel, fromWorkRegister.runFrom fuel fromWorkRegister.start (atWorkRegister f w padding) =
      some (true, ({ f with right := 3 :: (cells w ++ 4 :: padding) } : Frame).atAddress) :=
  ⟨_, run_fromWorkRegister_bounded f w padding⟩

private def afterWork (more : Bool) : Option (Fin growBoth.states) :=
  if more then some growBoth.start else none

private def growthRound : AlphabetMachine 4 := takeWork.link growBoth afterWork
private def repeatGrowth (more : Bool) (_ : C) : Bool := more

def growByCount : AlphabetMachine 4 := growthRound.repeatWhen repeatGrowth

private theorem growth_start : (growthRound.repeatWhen repeatGrowth).start = takeWork.start.castAdd growBoth.states :=
  rfl

theorem grow_by_count_run (left padding : List C) (time address input : Word) (spare used pending : Nat) :
    let f : Frame := ⟨left, time, address, input, workCount (2 * pending + spare) used pending padding⟩
    let out : Frame :=
      ⟨left, time ++ List.replicate pending false, address ++ List.replicate pending false, input,
        List.replicate (spare + used + pending + 2) 0 ++ padding⟩
    ∃ fuel, growByCount.runFrom fuel growByCount.start f.atAddress = some (false, out.atAddress) := by
  induction pending generalizing used time address with
  | zero =>
    obtain ⟨steps, read⟩ := take_work_run left padding time address input (2 * 0 + spare) used 0
    have stopped := takeWork.link_stop growBoth afterWork read rfl
    have halt := growthRound.repeat_stop repeatGrowth stopped rfl
    have count : spare + used + 2 = spare + (used + 2) := by omega
    refine ⟨steps, ?_⟩
    simpa only [growByCount, growth_start, returned, Nat.mul_zero, Nat.zero_add, Nat.add_zero, List.replicate_zero,
      List.append_nil, ← List.append_assoc, List.replicate_append_replicate, count, Nat.lt_irrefl, decide_false] using halt
  | succ pending ih =>
    let gap := 2 * pending + spare
    obtain ⟨steps, read⟩ := take_work_run left padding time address input (2 * (pending + 1) + spare) used (pending + 1)
    have spaces : List.replicate (2 * (pending + 1) + spare) (0 : C) = 0 :: 0 :: List.replicate gap 0 := by
      have length : 2 * (pending + 1) + spare = 2 + gap := by unfold gap; omega
      rw [length, ← List.replicate_append_replicate]
      rfl
    let f : Frame := ⟨left, time, address, input, workCount (2 * (pending + 1) + spare) used (pending + 1) padding⟩
    let mid : Frame := ⟨left, time, address, input, 0 :: 0 :: workCount gap (used + 1) pending padding⟩
    have consumed : takeWork.runFrom steps takeWork.start f.atAddress = some (true, mid.atAddress) := by
      simpa only [f, mid, spaces, returned, workCount, List.replicate_zero, List.nil_append, List.cons_append,
        Nat.zero_lt_succ, decide_true] using read
    obtain ⟨moved, grow⟩ := grow_both_run left (workCount gap (used + 1) pending padding) time address input
    have round := takeWork.link_continue growBoth afterWork consumed rfl grow
    obtain ⟨more, finishRun⟩ := ih (time ++ [false]) (address ++ [false]) (used + 1)
    have run := growthRound.repeat_continue repeatGrowth round rfl finishRun
    have count : spare + (used + 1) + pending + 2 = spare + used + (pending + 1) + 2 := by omega
    refine ⟨steps + moved + more, ?_⟩
    simpa only [growByCount, growth_start, f, count, List.append_assoc, List.singleton_append,
      List.replicate_succ] using run

theorem count_append (used pending : Nat) (right : List C) :
    workCount 0 used pending right = workCount 0 used pending [] ++ right := by
  simp [workCount, List.append_assoc]

theorem count_nonblank (used pending : Nat) (a : C) (mem : a ∈ workCount 0 used pending []) :
    a ≠ 0 := by
  intro empty
  subst a
  simp [workCount, List.mem_replicate] at mem

/-- Place the work count immediately after the input. Growth moves the
count with the input, so the free cells can all follow the count. -/
theorem grow_by_compact_count_run (left padding : List C) (time address input : Word) (spare used pending : Nat) :
    let f : Frame := ⟨left, time, address, input, workCount 0 used pending (List.replicate (2 * pending + spare) 0 ++ padding)⟩
    let out : Frame :=
      ⟨left, time ++ List.replicate pending false, address ++ List.replicate pending false, input,
        List.replicate (used + pending + 2 + spare) 0 ++ padding⟩
    ∃ fuel, growByCount.runFrom fuel growByCount.start f.atAddress = some (false, out.atAddress) := by
  induction pending generalizing used time address with
  | zero =>
    obtain ⟨steps, read⟩ := take_work_run left (List.replicate spare 0 ++ padding) time address input 0 used 0
    have stopped := takeWork.link_stop growBoth afterWork read rfl
    have halt := growthRound.repeat_stop repeatGrowth stopped rfl
    refine ⟨steps, ?_⟩
    simpa only [growByCount, growth_start, returned, Nat.mul_zero, Nat.zero_add, Nat.add_zero, List.replicate_zero,
      List.append_nil, List.nil_append, ← List.append_assoc, List.replicate_append_replicate,
      Nat.lt_irrefl, decide_false] using halt
  | succ pending ih =>
    let nextPad := List.replicate (2 * pending + spare) (0 : C) ++ padding
    let oldPad := List.replicate (2 * (pending + 1) + spare) (0 : C) ++ padding
    have spaces : oldPad = 0 :: 0 :: nextPad := by
      have length : 2 * (pending + 1) + spare = 2 + (2 * pending + spare) := by omega
      change List.replicate (2 * (pending + 1) + spare) (0 : C) ++ padding = _
      rw [length, ← List.replicate_append_replicate]
      rfl
    obtain ⟨steps, read⟩ := take_work_run left oldPad time address input 0 used (pending + 1)
    let f : Frame := ⟨left, time, address, input, workCount 0 used (pending + 1) oldPad⟩
    let count := workCount 0 (used + 1) pending []
    let mid : Frame := ⟨left, time, address, input, count ++ 0 :: 0 :: nextPad⟩
    have consumed : takeWork.runFrom steps takeWork.start f.atAddress = some (true, mid.atAddress) := by
      simpa only [f, mid, count, returned, List.replicate_zero, List.nil_append,
        Nat.zero_lt_succ, decide_true, ← spaces, ← count_append] using read
    obtain ⟨moved, grow⟩ := grow_both_framed_run left count nextPad time address input (count_nonblank _ _)
    have round := takeWork.link_continue growBoth afterWork consumed rfl grow
    obtain ⟨more, finishRun⟩ := ih (time ++ [false]) (address ++ [false]) (used + 1)
    have after : count ++ nextPad = workCount 0 (used + 1) pending nextPad := (count_append ..).symm
    rw [after] at round
    have run := growthRound.repeat_continue repeatGrowth round rfl finishRun
    have length : used + 1 + pending + 2 + spare = used + (pending + 1) + 2 + spare := by omega
    refine ⟨steps + moved + more, ?_⟩
    simpa only [growByCount, growth_start, f, oldPad, length, List.append_assoc, List.singleton_append,
      List.replicate_succ] using run

end FO2PO.Guarded.Alternation.TableauMachine
