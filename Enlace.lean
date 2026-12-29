import Orbita

/-! # The mixed bound only uses the lower bound −2 at the two fixed vertices. -/
namespace TwoFixed
variable {G W : Type} [AddCommGroup G] [Fintype G] [Fintype W]

def rev (b : G → ℤ) (z : G) := b (-z)

theorem sum_rev (b : G → ℤ) : ∑ z, rev b z = ∑ z, b z :=
  Equiv.sum_comp (Equiv.neg G) b

theorem corr_rev (b : G → ℤ) (t : G) : corr (rev b) t = corr b t := by
  refine Fintype.sum_equiv (Equiv.subLeft t) _ _ ?_
  intro x
  change b (-x) * b (-(x-t)) = b (t-x) * b (t-x-t)
  rw [neg_sub,show t-x-t = -x by abel,mul_comm]

theorem product_lower {x y : ℤ} (hx : Sign x) (hy : Sign y) : -1 ≤ x*y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> decide

variable {M : W → W → ℤ} {L R : G → W} {P : Bool → W} {a b d : G → ℤ}
  {e h : Bool → ℤ}

theorem mixed_bound (H : Lane M L R P a b e) (K : Lane M R L P d (rev b) h)
    (sg : ∀ i j, Sign (M i j)) (sy : ∀ i j, M i j = M j i)
    (t : G) (le : dot M (L 0) (R t) ≤ 0) :
    conv a b t + conv b d t ≤ 2 := by
  have hd (z : G) : d (z-t) = d (t-z) := by rw [← neg_sub t z,K.even sy]
  have fix (u : Bool) := product_lower ((H.signs sg).2.2 u) ((K.signs sg).2.2 u)
  rw [dot,H.decompose] at le
  simp only [H.self,H.other,H.fixed,K.self,K.other,K.fixed,sub_zero,rev,neg_sub,hd] at le
  unfold conv
  have := fix false
  have := fix true
  omega

theorem incompatible [DecidableEq W] (H : Lane M L R P a b e)
    (K : Lane M R L P d (rev b) h) (dis : ∀ x y, L x ≠ R y)
    (sg : ∀ i j, Sign (M i j)) (sy : ∀ i j, M i j = M j i)
    (dir : ∀ i, -M i i * row M i = |row M i|)
    (k : ℕ) (large : k < Fintype.card G) (big : 1 < Fintype.card G)
    (hm : Fintype.card G % 4 = 1) (size : Fintype.card W = 4*k)
    (safe : Safe M k) : False := by
  have odd : Odd (Fintype.card G) := ⟨Fintype.card G / 2,by omega⟩
  obtain ⟨s,unit,rl,cl⟩ := H.sharp sg sy dir k large big odd size safe
  obtain ⟨v,_,rr,cr⟩ := K.sharp sg sy dir k large big odd size safe
  rw [sum_rev] at v
  obtain ⟨sa,sb,_⟩ := H.signs sg
  have sd := (K.signs sg).1
  refine sequence_obstruction big hm a b d sa sb sd (H.even sy) (K.even sy) s v unit ?_ ?_
  · intro x
    by_cases hx : x = 0
    · rw [hx,corr_zero a sa,corr_zero d sd]
    have right := cr x hx
    rw [corr_rev] at right
    have left := cl x hx
    omega
  · intro t
    exact mixed_bound H K sg sy t
      (opposite_edge M sg k size safe _ _ (dis 0 t) (sy _ _) (rl 0) (rr t))

end TwoFixed
