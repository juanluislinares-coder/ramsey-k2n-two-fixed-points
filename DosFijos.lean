import Enlace

/-! # Two regular orbits under simultaneous translation and two fixed vertices -/
namespace TwoFixed
abbrev V (G : Type) := G ⊕ (G ⊕ Bool)
variable {G : Type} [AddCommGroup G]

def left (x : G) : V G := .inl x
def right (x : G) : V G := .inr (.inl x)
def pin (j : Bool) : V G := .inr (.inr j)

def shift (u : G) : V G → V G
  | .inl x => left (x+u)
  | .inr (.inl x) => right (x+u)
  | .inr (.inr j) => pin j

def rotation (u : G) : Equiv.Perm (V G) where
  toFun := shift u
  invFun := shift (-u)
  left_inv := by rintro (x|x|j) <;> simp [shift,left,right,pin]
  right_inv := by rintro (x|x|j) <;> simp [shift,left,right,pin]

/-- Only the colours of edges between distinct vertices are prescribed. -/
def Invariant (r : V G → V G → ℤ) : Prop :=
  ∀ (u : G) i j, i ≠ j → r (shift u i) (shift u j) = r i j

variable [Fintype G] [DecidableEq G]

theorem extend_invariant {r : V G → V G → ℤ} (inv : Invariant r)
    (u : G) (i j : V G) : fill r (shift u i) (shift u j) = fill r i j := by
  have total_eq : total r i = total r (shift u i) := by
    refine Fintype.sum_equiv (rotation u) _ _ ?_
    intro z
    change (if i=z then 0 else r i z) =
      if shift u i = shift u z then 0 else r (shift u i) (shift u z)
    by_cases h : i=z
    · simp [h]
    have ne : shift u i ≠ shift u z := (rotation u).injective.ne h
    rw [if_neg h,if_neg ne,inv u _ _ h]
  by_cases h : i=j
  · subst j; simp [fill,total_eq]
  have ne : shift u i ≠ shift u j := (rotation u).injective.ne h
  simp only [fill,if_neg h,if_neg ne,inv u _ _ h]

/-- Every invariant colouring has a monochromatic copy of K_{2,k+1}. -/
theorem forces (k : ℕ) (dim : Fintype.card G + 1 = 2*k)
    (big : 1 < Fintype.card G) (hm : Fintype.card G % 4 = 1)
    (r : V G → V G → ℤ) (sg : ∀ i j, i ≠ j → Sign (r i j))
    (sym : ∀ i j, r i j = r j i) (inv : Invariant r) :
    ∃ i j, i ≠ j ∧ ∃ e, Sign e ∧ k+1 ≤ common r i j e := by
  by_contra! contra
  have safe : Safe r k := by
    intro i j ne c hc
    have := contra i j ne c hc
    omega
  let M := fill r
  let a (y : G) := M (left 0) (left y)
  let b (y : G) := M (left 0) (right y)
  let d (y : G) := M (right 0) (right y)
  let e (u : Bool) := M (left 0) (pin u)
  let h (u : Bool) := M (right 0) (pin u)
  have H : Lane M left right pin a b e := by
    constructor
    · intro g; simp [V,Fintype.sum_sum_type,left,right,pin]; ring
    · intro x y eq; simpa [left] using eq
    · intro x u; simp [left,pin]
    · simp [pin]
    · intro x y
      simpa [M,a,left,shift,sub_eq_add_neg] using
        (extend_invariant inv (-x) (left x) (left y)).symm
    · intro x y
      simpa [M,b,left,right,shift,sub_eq_add_neg] using
        (extend_invariant inv (-x) (left x) (right y)).symm
    · intro x u
      simpa [M,e,left,pin,shift] using (extend_invariant inv (-x) (left x) (pin u)).symm
  have K : Lane M right left pin d (rev b) h := by
    constructor
    · intro g; rw [H.decompose]; ring
    · intro x y eq; simpa [right] using eq
    · intro x u; simp [right,pin]
    · simp [pin]
    · intro x y
      simpa [M,d,right,shift,sub_eq_add_neg] using
        (extend_invariant inv (-x) (right x) (right y)).symm
    · intro x y
      have sy : M (right x) (left y) = M (left y) (right x) := fill_symm r sym _ _
      rw [sy,H.other,rev,neg_sub]
    · intro x u
      simpa [M,h,right,pin,shift] using (extend_invariant inv (-x) (right x) (pin u)).symm
  have size : Fintype.card (V G) = 4*k := by simp [V]; omega
  exact incompatible H K (by intros; simp [left,right]) (fill_sign r sg) (fill_symm r sym)
    (fill_direction r sg k size) k (by omega) big hm size (fill_safe r k safe)

theorem odd_k (k : ℕ) (hk : Odd k) (large : 1 < k) (dim : Fintype.card G = 2*k-1)
    (r : V G → V G → ℤ) (sg : ∀ i j, i ≠ j → Sign (r i j))
    (sym : ∀ i j, r i j = r j i) (inv : Invariant r) :
    ∃ i j, i ≠ j ∧ ∃ e, Sign e ∧ k+1 ≤ common r i j e := by
  obtain ⟨j,hj⟩ := hk
  exact forces k (by omega) (by omega) (by omega) r sg sym inv

end TwoFixed
