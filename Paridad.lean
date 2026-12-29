import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! # Sign convolutions on an abelian group of odd order -/
open Finset
namespace TwoFixed

def Sign (z : ℤ) : Prop := z = 1 ∨ z = -1
def Signs {G : Type} (a : G → ℤ) : Prop := ∀ x, Sign (a x)
theorem Sign.square {x : ℤ} (h : Sign x) : x * x = 1 := by
  rcases h with h|h <;> simp [h]
theorem Sign.neg {x : ℤ} (h : Sign x) : Sign (-x) := by
  rcases h with h|h <;> simp [Sign,h]

variable {G : Type} [AddCommGroup G] [Fintype G]
def conv (a b : G → ℤ) (t : G) := ∑ x, a x * b (t-x)
def corr (a : G → ℤ) (t : G) := ∑ x, a x * a (x-t)
def minus (a : G → ℤ) (x : G) := (1-a x)/2

theorem sum_flip (a : G → ℤ) (t : G) : ∑ x, a (t-x) = ∑ x, a x :=
  Equiv.sum_comp (Equiv.subLeft t) a

theorem sum_shift (a : G → ℤ) (t : G) : ∑ x, a (x-t) = ∑ x, a x :=
  Equiv.sum_comp (Equiv.subRight t) a

theorem conv_comm (a b : G → ℤ) (t : G) : conv a b t = conv b a t := by
  refine Fintype.sum_equiv (Equiv.subLeft t) _ _ ?_
  intro x
  change a x * b (t-x) = b (t-x) * a (t-(t-x))
  rw [sub_sub_cancel, mul_comm]

theorem conv_sum (a b : G → ℤ) : ∑ t, conv a b t = (∑ x, a x) * ∑ x, b x := by
  unfold conv
  rw [sum_comm]
  simp_rw [← mul_sum, sum_shift, ← sum_mul]

theorem corr_sum (a : G → ℤ) : ∑ t, corr a t = (∑ x, a x) * ∑ x, a x := by
  unfold corr
  rw [sum_comm]
  simp_rw [← mul_sum, sum_flip, ← sum_mul]

theorem corr_zero (a : G → ℤ) (sa : Signs a) : corr a 0 = (Fintype.card G : ℤ) := by
  simp [corr, fun x => (sa x).square]

theorem conv_corr (a : G → ℤ) (ev : ∀ x, a (-x) = a x) (t : G) :
    conv a a t = corr a t := by
  apply sum_congr rfl
  intro x _
  rw [← neg_sub x t, ev]

theorem doubling (odd : Odd (Fintype.card G)) :
    Function.Injective (fun x : G => x+x) := by
  have co : (Nat.card G).Coprime 2 := by
    rw [Nat.card_eq_fintype_card, Nat.coprime_two_right]; exact odd
  simpa only [two_nsmul] using (co.nsmul_right_bijective (G := G)).injective

/-- Only the midpoint contributes modulo two. -/
theorem midpoint (odd : Odd (Fintype.card G)) (p : G → ℤ) (x : G) :
    (conv p p (x+x) : ZMod 2) = (p x : ZMod 2) * p x := by
  classical
  let r (z : G) := x+x-z
  let h (z : G) := (p z : ZMod 2) * p (r z)
  have invol (z : G) : r (r z) = z := sub_sub_cancel _ _
  have fixed (z : G) (e : r z = z) : z = x :=
    (doubling odd) ((sub_eq_iff_eq_add.mp e).symm)
  have zero : ∑ z ∈ univ.erase x, h z = 0 := by
    apply sum_involution (fun z _ => r z)
    · intro z _
      unfold h
      rw [invol, mul_comm (p (r z) : ZMod 2), ← two_mul]
      rw [show (2:ZMod 2) = 0 by decide, zero_mul]
    · intro z hz _ e
      exact (mem_erase.mp hz).1 (fixed z e)
    · intro z hz
      refine mem_erase.mpr ⟨?_,mem_univ _⟩
      intro e
      apply (mem_erase.mp hz).1
      rw [← invol z,e]
      simp [r]
    · intro z _; exact invol z
  unfold conv
  push_cast
  change ∑ z, h z = _
  rw [← add_sum_erase _ _ (mem_univ x),zero]
  simp [h,r]

theorem indicator_square (a : G → ℤ) (sa : Signs a) (t : G) :
    4 * conv (minus a) (minus a) t =
    (Fintype.card G : ℤ) - (∑ z, a z) - (∑ z, a z) + conv a a t := by
  have h (z : G) : 2 * minus a z = 1 - a z := by
    unfold minus
    rcases sa z with e|e <;> rw [e] <;> decide
  calc
    _ = ∑ z, (1 - a z - a (t-z) + a z * a (t-z)) := by
      rw [conv,mul_sum]
      apply sum_congr rfl
      intro z _
      rw [show 4 * (minus a z * minus a (t-z)) =
        (2 * minus a z) * (2 * minus a (t-z)) by ring,h,h]
      ring
    _ = _ := by simp [sum_add_distrib,sum_sub_distrib,sum_flip,conv]

theorem square_injective (odd : Odd (Fintype.card G)) (a d : G → ℤ)
    (sa : Signs a) (sd : Signs d) (s : ∑ x, a x = ∑ x, d x)
    (same : ∀ t, conv a a t = conv d d t) : a = d := by
  funext x
  have h : conv (minus a) (minus a) (x+x) = conv (minus d) (minus d) (x+x) := by
    have z := indicator_square a sa (x+x)
    rw [s, same] at z
    linarith [indicator_square d sd (x+x)]
  have eq := congrArg (fun z : ℤ => (z : ZMod 2)) h
  dsimp only at eq
  rw [midpoint odd,midpoint odd] at eq
  rcases sa x with e|e <;> rcases sd x with g|g <;> simp [minus,e,g] at eq ⊢

end TwoFixed
