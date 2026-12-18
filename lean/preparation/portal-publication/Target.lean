import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Fintype.BigOperators



/-- Index `t` selects at most one source in round `t + 1`. -/
abbrev YuWeightedBurning.Calendar (V : Type*) := ℕ → Option V

/-- Activation through a round, with the delay charged at the sending vertex. -/
inductive YuWeightedBurning.ActiveBy {V : Type*} (G : SimpleGraph V) (w : V → ℕ) (S : YuWeightedBurning.Calendar V) :
    ℕ → V → Prop
  | source {t r : ℕ} {v : V} (h : S t = some v) (ht : t + 1 ≤ r) : YuWeightedBurning.ActiveBy G w S r v
  | transmit {t r : ℕ} {u v : V} (h : YuWeightedBurning.ActiveBy G w S t u) (e : G.Adj u v)
      (ht : t + w u ≤ r) : YuWeightedBurning.ActiveBy G w S r v

/-- At the start of round `t + 1`, only activation through round `t` counts. -/
def YuWeightedBurning.Legal {V : Type*} (G : SimpleGraph V) (w : V → ℕ) (S : YuWeightedBurning.Calendar V) : Prop :=
  ∀ t v, S t = some v → ¬ YuWeightedBurning.ActiveBy G w S t v

def YuWeightedBurning.Completes {V : Type*} (G : SimpleGraph V) (w : V → ℕ) (S : YuWeightedBurning.Calendar V) (r : ℕ) :
    Prop :=
  ∀ v, YuWeightedBurning.ActiveBy G w S r v

def YuWeightedBurning.maximumDelay {V : Type*} [Fintype V] (w : V → ℕ) : ℕ :=
  Finset.univ.sup w



/-- The exact ceiling for every graph order at the specified maximum delay. -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V], ∀ (G : SimpleGraph V), G.Connected →
    ∀ w : V → ℕ, (∀ v, 0 < w v) →
      YuWeightedBurning.maximumDelay w = 3 →
      ∃ S : YuWeightedBurning.Calendar V, YuWeightedBurning.Legal G w S ∧
        YuWeightedBurning.Completes G w S (Nat.ceil (Real.sqrt ((Fintype.card V : ℝ) * (YuWeightedBurning.maximumDelay w : ℝ))))
