import Paridad

/-! # Diagonal completion of a two-colouring
The diagonal is ignored in the common-neighbour count. -/
open Finset
namespace TwoFixed

variable {W : Type} [Fintype W] [DecidableEq W]

def row (M : W → W → ℤ) (i : W) := ∑ z, M i z
def dot (M : W → W → ℤ) (i j : W) := ∑ z, M i z * M j z
def common (M : W → W → ℤ) (i j : W) (e : ℤ) :=
  (univ.filter fun z => z ≠ i ∧ z ≠ j ∧ M i z = e ∧ M j z = e).card

def Safe (M : W → W → ℤ) (k : ℕ) :=
  ∀ i j, i ≠ j → ∀ e, Sign e → common M i j e ≤ k

def total (r : W → W → ℤ) (i : W) := ∑ z, if i = z then 0 else r i z

def fill (r : W → W → ℤ) (i j : W) : ℤ :=
  if i = j then (if total r i < 0 then 1 else -1) else r i j

theorem common_formula_piece {x y e : ℤ} (hx : Sign x) (hy : Sign y) (he : Sign e) :
    4 * (if x=e ∧ y=e then (1:ℤ) else 0) = 1+e*x+e*y+x*y := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    rcases he with rfl|rfl <;> decide

theorem fill_sign (r : W → W → ℤ) (hr : ∀ x y, x ≠ y → Sign (r x y))
    (i j : W) : Sign (fill r i j) := by
  unfold fill
  split
  · split <;> simp [Sign]
  · exact hr _ _ ‹_›

theorem fill_symm (r : W → W → ℤ) (hs : ∀ x y, r x y = r y x) (i j : W) :
    fill r i j = fill r j i := by
  by_cases eq : i=j
  · rw [eq]
  · simp [fill,eq,Ne.symm eq,hs i j]

theorem fill_safe (r : W → W → ℤ) (k : ℕ) (h : Safe r k) : Safe (fill r) k := by
  intro i j ne e he
  have s : common (fill r) i j e = common r i j e := by
    unfold common
    congr 1
    apply filter_congr
    intro z _
    by_cases zi : z = i
    · simp [zi]
    by_cases zj : z = j
    · simp [zj]
    simp [fill, Ne.symm zi,Ne.symm zj]
  rw [s]
  exact h i j ne e he

theorem fill_direction (r : W → W → ℤ) (hr : ∀ x y, x ≠ y → Sign (r x y))
    (k : ℕ) (size : Fintype.card W = 4*k) (i : W) :
    -fill r i i * row (fill r) i = |row (fill r) i| := by
  have h : row (fill r) i = total r i + fill r i i := by
    have f (z : W) : fill r i z =
        (if i=z then 0 else r i z) + if i=z then fill r i i else 0 := by
      by_cases e : i=z
      · subst z; simp
      · simp [fill,e]
    unfold row
    rw [sum_congr rfl (fun z _ => f z), sum_add_distrib]
    simp [total]
  have p : 2 ∣ ∑ z, (fill r i z - 1) := by
    apply dvd_sum
    intro z _
    rcases fill_sign r hr i z with e|e <;> rw [e] <;> decide
  rw [sum_sub_distrib,sum_const,card_univ,size,nsmul_eq_mul,mul_one] at p
  change 2 ∣ row (fill r) i - (↑(4*k : ℕ) : ℤ) at p
  by_cases neg : total r i < 0
  · have e : fill r i i = 1 := by simp [fill,neg]
    rw [e,neg_mul,one_mul, abs_of_nonpos (by omega : row (fill r) i ≤ 0)]
  · have e : fill r i i = -1 := by simp [fill,neg]
    rw [e,neg_neg,one_mul, abs_of_nonneg (by omega : 0 ≤ row (fill r) i)]

theorem dot_bound (M : W → W → ℤ) (sg : ∀ x y, Sign (M x y)) (k : ℕ)
    (size : Fintype.card W = 4*k) (h : Safe M k)
    (i j : W) (ne : i ≠ j) (e : ℤ) (he : Sign e)
    (hi : M i i ≠ e ∨ M j i ≠ e) (hj : M i j ≠ e ∨ M j j ≠ e) :
    dot M i j + e * row M i + e * row M j ≤ 0 := by
  have f (z : W) :
      4 * (if z ≠ i ∧ z ≠ j ∧ M i z = e ∧ M j z = e then (1:ℤ) else 0) =
        1 + e*M i z + e*M j z + M i z*M j z := by
    rw [← common_formula_piece (sg i z) (sg j z) he]
    by_cases a : z=i
    · subst z; rcases hi with h|h <;> simp [h]
    by_cases b : z=j
    · subst z; rcases hj with h|h <;> simp [h]
    simp [a,b]
  have eq := sum_congr (s₁ := univ) rfl (fun z _ => f z)
  rw [← mul_sum, ← sum_filter] at eq
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,card_univ,size,
    ← mul_sum, Nat.cast_mul,Nat.cast_ofNat] at eq
  have bound := h i j ne e he
  unfold common at bound
  unfold dot row
  omega

theorem same_diagonal (M : W → W → ℤ) (sg : ∀ x y, Sign (M x y))
    (k : ℕ) (size : Fintype.card W = 4*k) (h : Safe M k)
    (i j : W) (ne : i ≠ j) (d : M i i = M j j) (s : row M i = row M j)
    (dir : -M i i * row M i = |row M i|) :
    dot M i j + 2 * |row M i| ≤ 0 := by
  have z : M i i ≠ -M i i := by rcases sg i i with e|e <;> omega
  have b := dot_bound M sg k size h i j ne _ (sg i i).neg (.inl z)
    (.inr (by rwa [← d]))
  rw [← s,dir] at b
  omega

theorem opposite_edge (M : W → W → ℤ) (sg : ∀ x y, Sign (M x y))
    (k : ℕ) (size : Fintype.card W = 4*k) (h : Safe M k)
    (i j : W) (ne : i ≠ j) (sym : M j i = M i j)
    (a : row M i = 0) (b : row M j = 0) : dot M i j ≤ 0 := by
  have z : M i j ≠ -M i j := by rcases sg i j with e|e <;> omega
  have v := dot_bound M sg k size h i j ne _ (sg i j).neg
    (.inr (by rwa [sym])) (.inl z)
  simpa [a,b] using v

end TwoFixed
