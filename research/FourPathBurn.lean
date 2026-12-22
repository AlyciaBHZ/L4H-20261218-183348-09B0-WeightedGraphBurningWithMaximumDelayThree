import Std.Tactic

/-! Arithmetic and permutation induction for the four-path case of
Tianxing Yu, arXiv:2612.24508v1, Question 5.2 (delay three).
The two base tables at t = 10 are hypotheses, checked separately in
FourPathBurn.py. This file makes no assumption about larger tables. -/
namespace FourPathBurn

def seats : Nat → List Nat
  | 0 => []
  | t + 1 => (2 * (t / 3) + 1) :: seats t

/-- An interior position with i predecessors and j successors can
be put strictly inside a single interval, by reordering the slots. -/
def Cross (x : List Nat) : Prop :=
  ∀ i j : Nat, 0 < i → 0 < j → i + j + 1 = x.sum →
    ∃ (u : List Nat) (d : Nat) (v : List Nat),
      x.Perm (u ++ d :: v) ∧ u.sum < i ∧ v.sum < j

theorem cross_cons {x : List Nat} {d : Nat} (h : Cross x)
    (big : d + 2 ≤ x.sum) : Cross (d :: x) := by
  intro i j hi hj he
  rw [List.sum_cons] at he
  by_cases q : d < i
  · obtain ⟨a, b, c, perm, ha, hc⟩ := h (i-d) j (by omega) hj (by omega)
    exact ⟨d::a, b, c, perm.cons d, by rw [List.sum_cons]; omega, hc⟩
  · obtain ⟨a, b, c, perm, ha, hc⟩ := h i (j-d) hi (by omega) (by omega)
    refine ⟨a, b, d::c, ?_, ha, by rw [List.sum_cons]; omega⟩
    have eq : x.Perm ((a ++ [b]) ++ c) := by simpa using perm
    simpa using List.perm_cons_append_cons d eq

/-- Four ordinary bins, including empty ones. -/
def Ordinary (t : Nat) : Prop :=
  ∀ a b c e : Nat, a + b + c + e = (seats t).sum →
    a ≠ 2 → b ≠ 2 → c ≠ 2 → e ≠ 2 →
    ∃ A B C E : List Nat, (seats t).Perm (A ++ (B ++ (C ++ E))) ∧
      A.sum = a ∧ B.sum = b ∧ C.sum = c ∧ E.sum = e

/-- The first bin is the host. The last bin need cover just the
one vertex that remains on the assisted two-vertex path. -/
def Assisted (t : Nat) : Prop :=
  ∀ l b c : Nat, 3 ≤ l → l + b + c + 2 = (seats t).sum →
    ∃ A B C E : List Nat, (seats t).Perm (A ++ (B ++ (C ++ E))) ∧
      l ≤ A.sum ∧ b ≤ B.sum ∧ c ≤ C.sum ∧ 1 ≤ E.sum ∧ Cross A

private theorem third {x A B C E : List Nat} (d : Nat)
    (h : x.Perm (A ++ (B ++ (C ++ E)))) :
    (d :: x).Perm (A ++ (B ++ ((d :: C) ++ E))) := by
  have eq : x.Perm ((A ++ B) ++ (C ++ E)) := by simpa using h
  simpa using List.perm_cons_append_cons d eq

private theorem fourth {x A B C E : List Nat} (d : Nat)
    (h : x.Perm (A ++ (B ++ (C ++ E)))) :
    (d :: x).Perm (A ++ (B ++ (C ++ (d :: E)))) := by
  have eq : x.Perm ((A ++ B ++ C) ++ E) := by simpa using h
  simpa using List.perm_cons_append_cons d eq

theorem room {t : Nat} (ht : 10 ≤ t) :
    4 * (2 * (t/3) + 1) + 9 ≤ (seats (t+1)).sum := by
  induction ht with
  | refl => decide
  | @step t ht ih =>
    have lower : 10 ≤ t := ht
    rw [seats, List.sum_cons]
    change 4 * (2 * ((t+1)/3) + 1) + 9 ≤ (2*((t+1)/3)+1) + (seats (t+1)).sum
    omega

theorem ordinary_step {t : Nat} (ht : 10 ≤ t) (h : Ordinary t) :
    Ordinary (t+1) := by
  intro a b c e he ha hb hc hd
  let d := 2 * (t/3) + 1
  have bound := room ht
  rw [seats, List.sum_cons] at bound he
  by_cases x : d + 3 ≤ a
  · obtain ⟨A,B,C,E,p,ha',hb',hc',hd'⟩ :=
      h (a-d) b c e (by omega) (by omega) hb hc hd
    exact ⟨d::A,B,C,E,p.cons d,by rw [List.sum_cons]; omega,hb',hc',hd'⟩
  by_cases y : d + 3 ≤ b
  · obtain ⟨A,B,C,E,p,ha',hb',hc',hd'⟩ :=
      h a (b-d) c e (by omega) ha (by omega) hc hd
    exact ⟨A,d::B,C,E,List.perm_cons_append_cons d p,ha',by rw [List.sum_cons]; omega,hc',hd'⟩
  by_cases z : d + 3 ≤ c
  · obtain ⟨A,B,C,E,p,ha',hb',hc',hd'⟩ :=
      h a b (c-d) e (by omega) ha hb (by omega) hd
    exact ⟨A,B,d::C,E,third d p,ha',hb',by rw [List.sum_cons]; omega,hd'⟩
  obtain ⟨A,B,C,E,p,ha',hb',hc',hd'⟩ :=
    h a b c (e-d) (by omega) ha hb hc (by omega)
  exact ⟨A,B,C,d::E,fourth d p,ha',hb',hc',by rw [List.sum_cons]; omega⟩

theorem assisted_step {t : Nat} (ht : 10 ≤ t) (h : Assisted t) :
    Assisted (t+1) := by
  intro l b c hl he
  let d := 2 * (t/3) + 1
  have bound := room ht
  rw [seats, List.sum_cons] at bound he
  by_cases y : d ≤ b
  · obtain ⟨A,B,C,E,p,ha,hb,hc,hd,f⟩ := h l (b-d) c hl (by omega)
    exact ⟨A,d::B,C,E,List.perm_cons_append_cons d p,ha,by rw [List.sum_cons]; omega,hc,hd,f⟩
  by_cases z : d ≤ c
  · obtain ⟨A,B,C,E,p,ha,hb,hc,hd,f⟩ := h l b (c-d) hl (by omega)
    exact ⟨A,B,d::C,E,third d p,ha,hb,by rw [List.sum_cons]; omega,hd,f⟩
  obtain ⟨A,B,C,E,p,ha,hb,hc,hd,f⟩ := h (l-d) b c (by omega) (by omega)
  exact ⟨d::A,B,C,E,p.cons d,by rw [List.sum_cons]; omega,hb,hc,hd,cross_cons f (by omega)⟩

theorem extend_tables (base : Ordinary 10 ∧ Assisted 10) {t : Nat}
    (ht : 10 ≤ t) : Ordinary t ∧ Assisted t := by
  induction ht with
  | refl => exact base
  | @step t ht ih => exact ⟨ordinary_step ht ih.1, assisted_step ht ih.2⟩

#print axioms cross_cons
#print axioms extend_tables
end FourPathBurn
