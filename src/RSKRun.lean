import RSKInsert

/-!
# Iterated RSK insertion and its left inverse

A state consists of the insertion tableau, the recording tableau, and the next
recording time.  Every transition is inverted by `undo`; consequently `run` is
injective on duplicate-free words.
-/

namespace LargestTypicalDegrees.RSK

theorem sorted_append_singleton_of_lt {row : List ℕ} {t : ℕ}
    (hs : row.SortedLT) (ht : ∀ v ∈ row, v < t) : (row ++ [t]).SortedLT := by
  rw [List.sortedLT_iff_pairwise] at hs ⊢
  rw [List.pairwise_append]
  refine ⟨hs, by simp, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst b
  exact ht a ha

theorem perm_appendAt {t : ℕ} {rows : List (List ℕ)} {r : ℕ}
    (hr : r ≤ rows.length) : (appendAt r t rows).flatten.Perm (t :: rows.flatten) := by
  induction rows generalizing r with
  | nil =>
      have : r = 0 := by simpa using hr
      subst r
      simp [appendAt]
  | cons row rows ih =>
      cases r with
      | zero =>
          simp only [appendAt, List.flatten_cons]
          exact ((List.perm_append_singleton t row).append_right rows.flatten)
      | succ r =>
          simp only [appendAt, List.flatten_cons]
          have h1 := (ih (by simpa using hr)).append_left row
          have h2 := (List.perm_append_singleton t row).append_right rows.flatten
          have h2' : (row ++ (t :: rows.flatten)).Perm (t :: (row ++ rows.flatten)) := by
            simpa [List.append_assoc] using h2
          exact h1.trans h2' 

theorem validRows_appendAt {t : ℕ} {rows : List (List ℕ)} {r : ℕ}
    (hv : ValidRows rows) (hn : NonemptyRows rows) (hr : r ≤ rows.length)
    (ht : ∀ v ∈ rows.flatten, v < t) : ValidRows (appendAt r t rows) := by
  constructor
  · induction rows generalizing r with
    | nil =>
        have : r = 0 := by simpa using hr
        subst r
        simp [appendAt, List.sortedLT_iff_pairwise]
    | cons row rows ih =>
        rcases validRows_cons hv with ⟨hs, htail⟩
        cases r with
        | zero =>
            simp only [appendAt, List.mem_cons, forall_eq_or_imp]
            refine ⟨sorted_append_singleton_of_lt hs ?_, htail.1⟩
            intro v hvrow
            exact ht v (by simp [hvrow])
        | succ r =>
            simp only [appendAt, List.mem_cons, forall_eq_or_imp]
            refine ⟨hs, ?_⟩
            apply ih htail (by intro row hrow; exact hn row (by simp [hrow]))
              (by simpa using hr)
            intro v hv
            exact ht v (by simp [hv])
  · have htnot : t ∉ rows.flatten := by
      intro hmem
      have := ht t hmem
      omega
    exact (perm_appendAt hr).nodup_iff.mpr (List.nodup_cons.mpr ⟨htnot, hv.2⟩)

theorem nonemptyRows_appendAt {t : ℕ} {rows : List (List ℕ)} {r : ℕ}
    (hn : NonemptyRows rows) (hr : r ≤ rows.length) : NonemptyRows (appendAt r t rows) := by
  induction rows generalizing r with
  | nil =>
      have : r = 0 := by simpa using hr
      subst r
      simp [appendAt, NonemptyRows]
  | cons row rows ih =>
      cases r with
      | zero =>
          intro r hr'
          simp only [appendAt, List.mem_cons] at hr'
          rcases hr' with rfl | hr'
          · simp
          · exact hn r (by simp [hr'])
      | succ r =>
          intro r' hr'
          simp only [appendAt, List.mem_cons] at hr'
          rcases hr' with rfl | hr'
          · exact hn r' (by simp)
          · exact ih (fun row hrow => hn row (by simp [hrow]))
              (by simpa using hr) r' hr' 

structure State where
  p : List (List ℕ)
  q : List (List ℕ)
  time : ℕ

/-- All invariants needed by both the inverse and the eventual standard-tableau
construction. -/
structure Good (s : State) : Prop where
  validP : ValidRows s.p
  nonemptyP : NonemptyRows s.p
  validQ : ValidRows s.q
  nonemptyQ : NonemptyRows s.q
  sameShape : SameShape s.p s.q
  timeBound : ∀ v ∈ s.q.flatten, v < s.time

/-- One actual RSK insertion and recording step. -/
def step (x : ℕ) (s : State) : State where
  p := (insert x s.p).1
  q := appendAt (insert x s.p).2 s.time s.q
  time := s.time + 1

/-- Reverse one RSK step. -/
def undo (s : State) : State × ℕ :=
  let r := findRow (s.time - 1) s.q
  let u := uninsertAt r s.p
  ({ p := u.1, q := dropLastAt r s.q, time := s.time - 1 }, u.2)

theorem length_eq_of_sameShape {p q : List (List ℕ)} (h : SameShape p q) :
    p.length = q.length := by
  have h' := congrArg List.length h
  simpa using h'

theorem undo_step {x : ℕ} {s : State} (hg : Good s) (hx : x ∉ s.p.flatten) :
    undo (step x s) = (s, x) := by
  have hr : (insert x s.p).2 ≤ s.q.length := by
    rw [← length_eq_of_sameShape hg.sameShape]
    exact insert_le_length x s.p
  have ht : s.time ∉ s.q.flatten := by
    intro hmem
    have := hg.timeBound s.time hmem
    omega
  have hf := findRow_appendAt hr ht
  have hd := dropLastAt_appendAt (v := s.time) hg.nonemptyQ hr
  have hu := uninsertAt_insert hg.validP hg.nonemptyP hx
  unfold undo step
  dsimp only
  simp only [Nat.add_sub_cancel]
  rw [hf, hu, hd]

theorem good_step {x : ℕ} {s : State} (hg : Good s) (hx : x ∉ s.p.flatten) :
    Good (step x s) := by
  have hr : (insert x s.p).2 ≤ s.q.length := by
    rw [← length_eq_of_sameShape hg.sameShape]
    exact insert_le_length x s.p
  refine ⟨validRows_insert hg.validP hx, nonemptyRows_insert hg.nonemptyP,
    validRows_appendAt hg.validQ hg.nonemptyQ hr hg.timeBound,
    nonemptyRows_appendAt hg.nonemptyQ hr, sameShape_step hg.sameShape, ?_⟩
  intro v hv
  have hp := perm_appendAt (t := s.time) hr
  have hv' := hp.mem_iff.mp hv
  simp only [List.mem_cons] at hv'
  rcases hv' with rfl | hv'
  · exact Nat.lt_succ_self _
  · exact (hg.timeBound v hv').trans (Nat.lt_succ_self _)

def emptyState : State := ⟨[], [], 0⟩

theorem good_empty : Good emptyState := by
  refine ⟨validRows_nil, ?_, validRows_nil, ?_, sameShape_nil, ?_⟩ <;>
    simp [emptyState, NonemptyRows]

/-- Iterate insertion from the empty pair. -/
def run (xs : List ℕ) : State := List.foldl (fun s x => step x s) emptyState xs

@[simp] theorem run_nil : run [] = emptyState := rfl

theorem run_concat (xs : List ℕ) (x : ℕ) : run (xs ++ [x]) = step x (run xs) := by
  simp [run, List.foldl_concat]

@[simp] theorem time_run (xs : List ℕ) : (run xs).time = xs.length := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih => simp [run_concat, step, ih]

/-- Insertion entries are precisely the input word. -/
theorem perm_run_p (xs : List ℕ) : (run xs).p.flatten.Perm xs := by
  induction xs using List.reverseRecOn with
  | nil => simp [run, emptyState]
  | append_singleton xs x ih =>
      rw [run_concat]
      exact (perm_insert x (run xs).p).trans
        ((ih.cons x).trans (List.perm_append_singleton x xs).symm)

/-- P and Q have the same shape after every run, with no freshness assumption. -/
theorem sameShape_run (xs : List ℕ) : SameShape (run xs).p (run xs).q := by
  induction xs using List.reverseRecOn with
  | nil => exact sameShape_nil
  | append_singleton xs x ih =>
      rw [run_concat]
      exact sameShape_step ih

/-- Recording entries are precisely the initial segment of natural numbers. -/
theorem perm_run_q (xs : List ℕ) : (run xs).q.flatten.Perm (List.range xs.length) := by
  induction xs using List.reverseRecOn with
  | nil => simp [run, emptyState]
  | append_singleton xs x ih =>
      rw [run_concat]
      have hr : (insert x (run xs).p).2 ≤ (run xs).q.length := by
        rw [← length_eq_of_sameShape (sameShape_run xs)]
        exact insert_le_length x (run xs).p
      have hp := perm_appendAt (t := (run xs).time) hr
      have hrest := (ih.cons (run xs).time).trans
        (List.perm_append_singleton (run xs).time (List.range xs.length)).symm
      have h := hp.trans hrest
      simpa [time_run, List.range_succ, step] using h

/-- All run invariants hold for a duplicate-free word. -/
theorem good_run {xs : List ℕ} (hx : xs.Nodup) : Good (run xs) := by
  induction xs using List.reverseRecOn with
  | nil => simpa using good_empty
  | append_singleton xs x ih =>
      have hx' : x ∉ xs ∧ xs.Nodup := by
        simpa [List.concat_eq_append] using (List.nodup_concat xs x).mp (by
          simpa [List.concat_eq_append] using hx)
      have hmem : x ∉ (run xs).p.flatten := by
        intro h
        exact hx'.1 ((perm_run_p xs).mem_iff.mp h)
      rw [run_concat]
      exact good_step (ih hx'.2) hmem

theorem undo_run_concat {xs : List ℕ} {x : ℕ} (hx : (xs ++ [x]).Nodup) :
    undo (run (xs ++ [x])) = (run xs, x) := by
  have hx' : x ∉ xs ∧ xs.Nodup := by
    simpa [List.concat_eq_append] using (List.nodup_concat xs x).mp (by
      simpa [List.concat_eq_append] using hx)
  have hmem : x ∉ (run xs).p.flatten := by
    intro h
    exact hx'.1 ((perm_run_p xs).mem_iff.mp h)
  rw [run_concat]
  exact undo_step (good_run hx'.2) hmem

/-- The complete insertion/recording algorithm is injective on duplicate-free
words. -/
theorem run_injective {xs ys : List ℕ} (hx : xs.Nodup) (hy : ys.Nodup)
    (h : run xs = run ys) : xs = ys := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
      have ht := congrArg (fun s : State => s.time) h
      simp only [time_run, List.length_nil] at ht
      have : ys.length = 0 := ht.symm
      simpa using List.length_eq_zero_iff.mp this
  | append_singleton xs x ih =>
      rcases ys.eq_nil_or_concat with rfl | ⟨ys, y, rfl⟩
      · have ht := congrArg (fun s : State => s.time) h
        simp [emptyState] at ht
      · simp only [List.concat_eq_append] at hy h ⊢
        have hux := undo_run_concat hx
        have huy := undo_run_concat hy
        have hu : (run xs, x) = (run ys, y) := by
          rw [← hux, ← huy]
          exact congrArg undo h
        have hp : run xs = run ys := congrArg Prod.fst hu
        have hxy : x = y := congrArg Prod.snd hu
        have hxs : xs.Nodup := (List.nodup_append.mp hx).1
        have hys : ys.Nodup := (List.nodup_append.mp hy).1
        have hpref := ih hxs hys hp
        rw [hpref, hxy]

end LargestTypicalDegrees.RSK
