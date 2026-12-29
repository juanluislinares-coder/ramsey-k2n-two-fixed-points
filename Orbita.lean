import Colores
import Saturacion

/-! # A single orbit of size 2k-1 with two fixed vertices -/
open Finset
namespace TwoFixed

variable {W G : Type} [Fintype W] [DecidableEq W] [AddCommGroup G] [Fintype G]

/-- The indexing rules for one moving orbit. The functions take values in ℤ. -/
structure Lane (M : W → W → ℤ) (L R : G → W) (P : Bool → W)
    (a b : G → ℤ) (e : Bool → ℤ) : Prop where
  decompose : ∀ g : W → ℤ, ∑ z, g z =
    (∑ x, g (L x)) + (∑ x, g (R x)) + g (P false) + g (P true)
  inj : Function.Injective L
  sep : ∀ x u, L x ≠ P u
  ends : P false ≠ P true
  self : ∀ x y, M (L x) (L y) = a (y-x)
  other : ∀ x y, M (L x) (R y) = b (y-x)
  fixed : ∀ x u, M (L x) (P u) = e u

variable {M : W → W → ℤ} {L R : G → W} {P : Bool → W} {a b : G → ℤ}
    {e : Bool → ℤ}

omit [DecidableEq W] in
theorem Lane.signs (H : Lane M L R P a b e) (sg : ∀ i j, Sign (M i j)) :
    Signs a ∧ Signs b ∧ ∀ i, Sign (e i) := by
  refine ⟨fun x => ?_, fun x => ?_, fun u => ?_⟩
  · simpa only [H.self,sub_zero] using sg (L 0) (L x)
  · simpa only [H.other,sub_zero] using sg (L 0) (R x)
  · simpa only [H.fixed] using sg (L 0) (P u)

omit [DecidableEq W] in
theorem Lane.even (H : Lane M L R P a b e) (sy : ∀ i j, M i j = M j i) :
    ∀ x, a (-x) = a x := by
  intro x
  simpa only [H.self,zero_sub,sub_zero] using sy (L x) (L 0)

theorem Lane.balance (H : Lane M L R P a b e) (sg : ∀ i j, Sign (M i j))
    (sy : ∀ i j, M i j = M j i) (k : ℕ) (large : k < Fintype.card G)
    (safe : Safe M k) : e false + e true = 0 := by
  have sign := (H.signs sg).2.2
  have dif : e false ≠ e true := by
    intro same
    have le := safe (P false) (P true) H.ends (e false) (sign false)
    have sub : univ.image L ⊆ univ.filter (fun z => z ≠ P false ∧ z ≠ P true ∧
        M (P false) z = e false ∧ M (P true) z = e false) := by
      intro z hz
      obtain ⟨x,_,rfl⟩ := mem_image.mp hz
      refine mem_filter.mpr ⟨mem_univ _,H.sep _ _,H.sep _ _,?_,?_⟩
      · rw [sy,H.fixed]
      · rw [sy,H.fixed,same]
    have cnt := card_le_card sub
    rw [card_image_of_injective _ H.inj, card_univ] at cnt
    unfold common at le
    omega
  rcases sign false with p|p <;> rcases sign true with q|q <;> omega

omit [DecidableEq W] in
theorem Lane.sum (H : Lane M L R P a b e) (bal : e false + e true = 0) (x : G) :
    row M (L x) = (∑ z, a z) + ∑ z, b z := by
  rw [row,H.decompose]
  simp only [H.self,H.other,H.fixed,sum_shift]
  omega

omit [DecidableEq W] in
theorem Lane.gram (H : Lane M L R P a b e) (sg : ∀ i j, Sign (M i j)) (t : G) :
    dot M (L 0) (L t) = corr a t + corr b t + 2 := by
  have se := (H.signs sg).2.2
  rw [dot,H.decompose]
  simp only [H.self,H.other,H.fixed,sub_zero, (se false).square, (se true).square, corr]
  ring

theorem Lane.sharp (H : Lane M L R P a b e) (sg : ∀ i j, Sign (M i j))
    (sy : ∀ i j, M i j = M j i)
    (dir : ∀ i, -M i i * row M i = |row M i|)
    (k : ℕ) (large : k < Fintype.card G) (big : 1 < Fintype.card G)
    (odd : Odd (Fintype.card G)) (size : Fintype.card W = 4*k)
    (safe : Safe M k) :
    ((∑ z, a z) + ∑ z, b z = 0) ∧ Sign (∑ z, b z) ∧ (∀ t, row M (L t) = 0) ∧
    (∀ t, t ≠ 0 → corr a t + corr b t = -2) := by
  have bal := H.balance sg sy k large safe
  have rows (t : G) : row M (L 0) = row M (L t) := by rw [H.sum bal,H.sum bal]
  have le (t : G) (ht : t ≠ 0) : corr a t + corr b t + 2 + 2 * |row M (L 0)| ≤ 0 := by
    rw [← H.gram sg]
    exact same_diagonal M sg k size safe _ _ (H.inj.ne ht.symm)
      (by simp only [H.self,sub_self]) (rows t) (dir _)
  obtain ⟨sa,sb,_⟩ := H.signs sg
  obtain ⟨r,u,c⟩ := saturated big odd a b sa sb _ (abs_nonneg _) le
  have zero := abs_eq_zero.mp r
  exact ⟨(H.sum bal 0).symm.trans zero, u, fun t => (rows t).symm.trans zero, c⟩

end TwoFixed
