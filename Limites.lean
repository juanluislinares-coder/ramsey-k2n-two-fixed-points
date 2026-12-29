import DosFijos

/-! # Boundary examples, evaluated by the kernel. -/
namespace TwoFixed
variable {G : Type}

def side : V G → Bool
  | .inl _ => false
  | .inr (.inl _) => true
  | .inr (.inr u) => u

def mark : V G → Option G
  | .inl x => some x
  | .inr (.inl x) => some x
  | .inr (.inr _) => none

def cliques (i j : V (ZMod 3)) : ℤ :=
  if side i = side j ∨ mark i = mark j then 1 else -1

def triangle (i j : V (ZMod 1)) : ℤ :=
  if i = pin true ∨ j = pin true then -1 else 1

def ExampleAt [Fintype G] [DecidableEq G] [AddCommGroup G]
    (k : ℕ) (r : V G → V G → ℤ) : Prop :=
  (∀ i j, i ≠ j → Sign (r i j)) ∧ (∀ i j, r i j = r j i) ∧ Invariant r ∧ Safe r k

set_option maxHeartbeats 2500000 in
theorem three : ExampleAt 2 cliques := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold Sign; decide +kernel
  · decide +kernel
  · unfold Invariant; decide +kernel
  · have bound : ∀ i j, i ≠ j → common cliques i j 1 ≤ 2 ∧ common cliques i j (-1) ≤ 2 :=
      by decide +kernel
    intro i j ne e se
    rcases se with rfl|rfl
    · exact (bound i j ne).1
    · exact (bound i j ne).2

theorem one : ExampleAt 1 triangle := by
  refine ⟨?_,?_,?_,?_⟩
  · unfold Sign; decide +kernel
  · decide +kernel
  · unfold Invariant; decide +kernel
  · have bound : ∀ i j, i ≠ j → common triangle i j 1 ≤ 1 ∧ common triangle i j (-1) ≤ 1 :=
      by decide +kernel
    intro i j ne e se
    rcases se with rfl|rfl
    · exact (bound i j ne).1
    · exact (bound i j ne).2

end TwoFixed
