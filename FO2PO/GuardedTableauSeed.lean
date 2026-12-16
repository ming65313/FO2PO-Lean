import FO2PO.GuardedTableauEdits

/-! The target layout of the raw-input initializer. A fixed increase of
the polynomial address degree suffices for the two exponential-width
registers, the input and the boundary markers. -/
namespace FO2PO.Guarded.Alternation.TableauFrame

open FO2PO.Statements
open FO2PO.Statements.TableauRegisterTape
open FO2PO.Statements.AlternatingTableau.Binary (start)

theorem counted_capacity (degree n : Nat) :
    3 * Complexity.single degree n + n + 13 ≤ 2 ^ Complexity.poly (degree + 3) n := by
  let p := Complexity.poly degree n
  let r := Complexity.single degree n
  have pPos : 0 < p := Nat.pow_pos (by omega)
  have rPos : 0 < r := Nat.two_pow_pos _
  have sq : 4 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 2
  have cube := Nat.mul_le_mul_right (n + 2) sq
  rw [← Nat.pow_succ] at cube
  change 4 * (n + 2) ≤ (n + 2) ^ 3 at cube
  have width : p + (n + 5) ≤ Complexity.poly (degree + 3) n := by
    change p + (n + 5) ≤ (n + 2) ^ (degree + 3)
    rw [Nat.pow_add]
    change p + (n + 5) ≤ p * (n + 2) ^ 3
    calc
      p + (n + 5) ≤ p * 1 + p * (n + 5) :=
        Nat.add_le_add (by simp) (Nat.le_mul_of_pos_left _ pPos)
      _ = p * (1 + (n + 5)) := (Nat.mul_add ..).symm
      _ ≤ p * (n + 2) ^ 3 := Nat.mul_le_mul_left p (by omega)
  have base : n + 1 ≤ 2 ^ n := by have h := Nat.lt_two_pow_self (n := n); omega
  have space : n + 16 ≤ 2 ^ (n + 5) := by
    have multiples := Nat.mul_le_mul_right 32 base
    rw [Nat.pow_add]
    change n + 16 ≤ 2 ^ n * 32
    omega
  calc
    3 * r + n + 13 = 3 * r + (n + 13) := by omega
    _ ≤ r * 3 + r * (n + 13) :=
      Nat.add_le_add (Nat.le_of_eq (Nat.mul_comm 3 r)) (Nat.le_mul_of_pos_left _ rPos)
    _ = r * (3 + (n + 13)) := (Nat.mul_add ..).symm
    _ ≤ r * 2 ^ (n + 5) := Nat.mul_le_mul_left r (by omega)
    _ = 2 ^ (p + (n + 5)) := (Nat.pow_add ..).symm
    _ ≤ 2 ^ Complexity.poly (degree + 3) n := Nat.pow_le_pow_right (by decide) width

theorem frame_capacity (degree n : Nat) :
    2 * Complexity.single degree n + n + 11 ≤ 2 ^ Complexity.poly (degree + 3) n := by
  have bound := counted_capacity degree n
  omega

def seed (degree : Nat) (input : Word) : Frame :=
  let exponent := Complexity.single degree input.length
  let capacity := 2 ^ Complexity.poly (degree + 3) input.length
  { left := []
    time := initialWord exponent
    address := initialWord exponent
    input := input
    right := List.replicate (capacity - (2 * exponent + input.length + 11)) 0 }

theorem seed_size (degree : Nat) (input : Word) :
    (seed degree input).size = 2 ^ Complexity.poly (degree + 3) input.length := by
  have cap := frame_capacity degree input.length
  simp only [seed, Frame.size, List.length_nil, Nat.zero_add, (initialWord_spec _).1, List.length_replicate]
  omega

theorem seed_represents (degree : Nat) (input : Word) (states : Nat) :
    Represents (seed degree input) (Complexity.single degree input.length)
      (start states (Complexity.double degree input.length)) := by
  let e := Complexity.single degree input.length
  exact ⟨(initialWord_spec e).1, (initialWord_spec e).1, (initialWord_spec e).2, (initialWord_spec e).2⟩

end FO2PO.Guarded.Alternation.TableauFrame
