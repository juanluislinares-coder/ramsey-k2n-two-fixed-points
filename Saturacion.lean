import Paridad

/-! # Bounds on one orbit and on the cross block -/
open Finset
namespace TwoFixed
variable {G : Type} [AddCommGroup G] [Fintype G]

omit [AddCommGroup G] in
theorem sum_odd (a : G → ℤ) (sa : Signs a) (odd : Odd (Fintype.card G)) :
    (∑ x, a x) % 2 = 1 := by
  have h : 2 ∣ ∑ x, (a x - 1) := by
    apply dvd_sum
    intro x _
    rcases sa x with e|e <;> rw [e] <;> decide
  rw [sum_sub_distrib] at h
  simp only [sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  obtain ⟨m,hm⟩ := odd
  omega

theorem saturated (big : 1 < Fintype.card G) (odd : Odd (Fintype.card G))
    (a b : G → ℤ) (sa : Signs a) (sb : Signs b)
    (r : ℤ) (pos : 0 ≤ r)
    (le : ∀ x, x ≠ 0 → corr a x + corr b x + 2 + 2*r ≤ 0) :
    r = 0 ∧ Sign (∑ x, b x) ∧
    ∀ x, x ≠ 0 → corr a x + corr b x = -2 := by
  classical
  let f (x : G) := corr a x + corr b x + 2 + 2*r
  have z : f 0 = 2*(Fintype.card G:ℤ) + 2 + 2*r := by
    unfold f; rw [corr_zero a sa,corr_zero b sb]; ring
  have eq : (∑ x ∈ univ.erase (0:G), f x) =
      (∑ x, a x)^2 + (∑ x, b x)^2 - 2 + 2*((Fintype.card G:ℤ)-1)*r := by
    have e := add_sum_erase univ f (mem_univ 0)
    rw [z] at e
    have t : ∑ x, f x = (∑ x, a x)^2 + (∑ x, b x)^2 +
        (Fintype.card G:ℤ)*2 + (Fintype.card G:ℤ)*(2*r) := by
      simp only [f,sum_add_distrib,corr_sum,sum_const,card_univ,nsmul_eq_mul,pow_two]
    rw [t] at e
    linarith
  have lo (v : ℤ) (h : v % 2 = 1) : 1 ≤ v^2 := by
    rcases (show v ≤ -1 ∨ 1 ≤ v by omega) with p|p <;> nlinarith
  have ha := lo _ (sum_odd a sa odd)
  have hb := lo _ (sum_odd b sb odd)
  have hr : 2*r ≤ 2*((Fintype.card G:ℤ)-1)*r := by
    have card : (2:ℤ) ≤ Fintype.card G := by omega
    nlinarith
  have neg : ∀ x ∈ univ.erase (0:G), f x ≤ 0 :=
    fun x hx => le x (mem_erase.mp hx).1
  have H := sum_nonpos neg
  have hz : r = 0 := by linarith
  have sq : (∑ x, b x)^2 = 1 := by linarith
  refine ⟨hz,?_,?_⟩
  · rcases (show (∑ x, b x) ≤ -1 ∨ 1 ≤ ∑ x, b x by have := sum_odd b sb odd; omega) with p|p
    · right; nlinarith
    · left; nlinarith
  intro x ne
  have zero : ∑ x ∈ univ.erase (0:G), f x = 0 := by linarith
  have q := (sum_eq_zero_iff_of_nonpos neg).mp zero x (mem_erase.mpr ⟨ne,mem_univ _⟩)
  unfold f at q
  omega

theorem cross_obstruction (big : 1 < Fintype.card G) (hm : Fintype.card G % 4 = 1)
    (a b : G → ℤ) (sa : Signs a) (sb : Signs b)
    (sum : (∑ x, a x) + ∑ x, b x = 0) (unit : Sign (∑ x, b x))
    (upper : ∀ x, conv a b x ≤ 1) : False := by
  have neg (x : G) : conv a b x ≤ -1 := by
    have e : 4 ∣ ∑ y, (1 + a y + b (x-y) + a y * b (x-y)) := by
      apply dvd_sum
      intro y _
      rcases sa y with p|p <;> rcases sb (x-y) with q|q <;> rw [p,q] <;> decide
    simp only [sum_add_distrib,sum_flip,sum_const,card_univ,nsmul_eq_mul,mul_one] at e
    have u := upper x
    unfold conv at u ⊢
    omega
  have small := sum_le_sum (s := univ) (fun x _ => neg x)
  rw [conv_sum,sum_const,card_univ,nsmul_eq_mul] at small
  have h := unit.square
  rw [show (∑ x, a x) = -∑ x, b x by omega,neg_mul,h] at small
  omega

theorem sequence_obstruction (big : 1 < Fintype.card G) (hm : Fintype.card G % 4 = 1)
    (a b d : G → ℤ) (sa : Signs a) (sb : Signs b) (sd : Signs d)
    (ea : ∀ x, a (-x) = a x) (ed : ∀ x, d (-x) = d x)
    (s : (∑ x, a x) + ∑ x, b x = 0) (t : (∑ x, d x) + ∑ x, b x = 0)
    (unit : Sign (∑ x, b x)) (corrs : ∀ x, corr a x = corr d x)
    (mixed : ∀ x, conv a b x + conv b d x ≤ 2) : False := by
  have odd : Odd (Fintype.card G) := ⟨Fintype.card G / 2,by omega⟩
  have ad : a = d := square_injective odd a d sa sd (by omega) fun x => by
    rw [conv_corr a ea,conv_corr d ed,corrs]
  subst d
  apply cross_obstruction big hm a b sa sb s unit
  intro x
  have h := mixed x
  rw [conv_comm b a] at h
  omega

end TwoFixed
