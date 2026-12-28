import RSKRun

/-!
# Column and Young-shape invariants for Schensted insertion

`RowBelow a b` says that `b` is no longer than `a` and is strictly larger in
every column.  A chain of these relations is precisely the adjacent-row form
of the standard-tableau column conditions.
-/

namespace LargestTypicalDegrees.RSK

def RowBelow : List ℕ → List ℕ → Prop
  | _, [] => True
  | [], _ :: _ => False
  | a :: as, b :: bs => a < b ∧ RowBelow as bs

@[simp] theorem rowBelow_nil_right (a : List ℕ) : RowBelow a [] := by
  cases a <;> simp [RowBelow]

@[simp] theorem rowBelow_cons_cons {a b : ℕ} {as bs : List ℕ} :
    RowBelow (a :: as) (b :: bs) ↔ a < b ∧ RowBelow as bs := Iff.rfl

theorem RowBelow.length_le {a b : List ℕ} (h : RowBelow a b) : b.length ≤ a.length := by
  induction a generalizing b with
  | nil => cases b with
    | nil => simp
    | cons b bs => simp [RowBelow] at h
  | cons a as ih =>
      cases b with
      | nil => simp
      | cons b bs =>
          simp only [rowBelow_cons_cons] at h
          simp only [List.length_cons]
          have := ih h.2
          omega

theorem RowBelow.trans {a b c : List ℕ} (hab : RowBelow a b) (hbc : RowBelow b c) :
    RowBelow a c := by
  induction a generalizing b c with
  | nil => cases c with
    | nil => trivial
    | cons c cs =>
        cases b with
        | nil => simp [RowBelow] at hbc
        | cons b bs => simp [RowBelow] at hab
  | cons a as ih =>
      cases c with
      | nil => trivial
      | cons c cs =>
          cases b with
          | nil => simp [RowBelow] at hbc
          | cons b bs =>
              rw [rowBelow_cons_cons] at hab hbc ⊢
              exact ⟨hab.1.trans hbc.1, ih hab.2 hbc.2⟩

theorem rowBelow_bump_above {x : ℕ} {a new : List ℕ} {o : Option ℕ}
    {b : List ℕ} (hab : RowBelow a b) (hb : bump x a = (new, o)) : RowBelow new b := by
  induction a generalizing x new o b with
  | nil =>
      cases b with
      | nil =>
          simp only [bump_nil] at hb
          cases hb
          exact rowBelow_nil_right _
      | cons b bs => simp [RowBelow] at hab
  | cons a as ih =>
      cases b with
      | nil => exact rowBelow_nil_right _
      | cons b bs =>
          rw [rowBelow_cons_cons] at hab
          by_cases hxa : x < a
          · rw [bump_cons_of_lt as hxa] at hb
            cases hb
            rw [rowBelow_cons_cons]
            exact ⟨hxa.trans hab.1, hab.2⟩
          · cases htail : bump x as with
            | mk newTail opt =>
                cases opt with
                | none =>
                    rw [bump_cons_of_not_lt as hxa, htail] at hb
                    cases hb
                    rw [rowBelow_cons_cons]
                    exact ⟨hab.1, ih hab.2 htail⟩
                | some y =>
                    rw [bump_cons_of_not_lt as hxa, htail] at hb
                    cases hb
                    rw [rowBelow_cons_cons]
                    exact ⟨hab.1, ih hab.2 htail⟩

/-- A displaced value can start a new row below the bumped row. -/
theorem rowBelow_singleton_bump_some {x y : ℕ} {a new : List ℕ}
    (hx : x ∉ a) (hb : bump x a = (new, some y)) : RowBelow new [y] := by
  induction a generalizing x new y with
  | nil => simp [bump] at hb
  | cons a as ih =>
      by_cases hxa : x < a
      · rw [bump_cons_of_lt as hxa] at hb
        cases hb
        exact ⟨hxa, rowBelow_nil_right _⟩
      · have hax : a < x := by
          have hne : a ≠ x := by intro h; subst a; exact hx (by simp)
          omega
        cases htail : bump x as with
        | mk newTail opt =>
            cases opt with
            | none =>
                rw [bump_cons_of_not_lt as hxa, htail] at hb
                simp at hb
            | some z =>
                rw [bump_cons_of_not_lt as hxa, htail] at hb
                simp only [Prod.mk.injEq] at hb
                rcases hb with ⟨hnew, hzy⟩
                cases hnew
                have hzy' : z = y := Option.some.inj hzy
                subst z
                have hxy : x < y := bump_some_lt htail
                exact ⟨hax.trans hxy, rowBelow_nil_right _⟩

/-- The central two-row bumping lemma. -/
theorem rowBelow_bump {x y : ℕ} {a anew b bnew : List ℕ} {o : Option ℕ}
    (hab : RowBelow a b) (hx : x ∉ a) (hy : y ∉ b)
    (ha : bump x a = (anew, some y)) (hb : bump y b = (bnew, o)) :
    RowBelow anew bnew := by
  induction a generalizing x y anew b bnew o with
  | nil => simp [bump] at ha
  | cons a as ih =>
      cases b with
      | nil =>
          simp only [bump_nil] at hb
          cases hb
          exact rowBelow_singleton_bump_some hx ha
      | cons b bs =>
          rw [rowBelow_cons_cons] at hab
          by_cases hxa : x < a
          · rw [bump_cons_of_lt as hxa] at ha
            cases ha
            rw [bump_cons_of_lt bs hab.1] at hb
            cases hb
            rw [rowBelow_cons_cons]
            exact ⟨hxa, hab.2⟩
          · have hax : a < x := by
              have hne : a ≠ x := by intro h; subst a; exact hx (by simp)
              omega
            cases htail : bump x as with
            | mk newTail opt =>
                cases opt with
                | none =>
                    rw [bump_cons_of_not_lt as hxa, htail] at ha
                    simp at ha
                | some z =>
                    rw [bump_cons_of_not_lt as hxa, htail] at ha
                    simp only [Prod.mk.injEq] at ha
                    rcases ha with ⟨hnew, hzy⟩
                    cases hnew
                    have hzy' : z = y := Option.some.inj hzy
                    subst z
                    have hxz : x < y := bump_some_lt htail
                    by_cases hzb : y < b
                    · rw [bump_cons_of_lt bs hzb] at hb
                      cases hb
                      rw [rowBelow_cons_cons]
                      exact ⟨hax.trans hxz, rowBelow_bump_above hab.2 htail⟩
                    · have hbz : b < y := by
                        have hne : b ≠ y := by intro h; subst b; exact hy (by simp)
                        omega
                      cases hb' : bump y bs with
                      | mk newBs opt' =>
                          rw [bump_cons_of_not_lt bs hzb, hb'] at hb
                          cases hb
                          rw [rowBelow_cons_cons]
                          refine ⟨hab.1, ?_⟩
                          exact ih hab.2 (by
                            intro hmem
                            exact hx (by simp [hmem])) (by
                            intro hmem
                            exact hy (by simp [hmem])) htail hb'


/-- Compatibility with the first row produced by the recursive insertion. -/
theorem rowBelow_head_insert_some {x y : ℕ} {row new : List ℕ}
    {rows : List (List ℕ)} {z : List ℕ}
    (hc : List.IsChain RowBelow (row :: rows)) (hv : ValidRows (row :: rows))
    (hx : x ∉ (row :: rows).flatten) (hb : bump x row = (new, some y))
    (hz : z ∈ (insert y rows).1.head?) : RowBelow new z := by
  have hxrow : x ∉ row := by
    intro hmem
    apply hx
    simp [hmem]
  cases rows with
  | nil =>
      simp [insert] at hz
      subst z
      exact rowBelow_singleton_bump_some hxrow hb
  | cons b bs =>
      have hyb : y ∉ b := by
        have hy := not_mem_flatten_cons_of_mem_head hv (bump_some_mem_old hb)
        intro hmem
        exact hy (by simp [hmem])
      have hhead : RowBelow row b := List.IsChain.rel_head hc
      cases hb' : bump y b with
      | mk newB opt =>
          cases opt with
          | none =>
              rw [insert_cons_none hb'] at hz
              simp at hz
              subst z
              exact rowBelow_bump hhead hxrow hyb hb hb'
          | some w =>
              rw [insert_cons_some hb'] at hz
              simp at hz
              subst z
              exact rowBelow_bump hhead hxrow hyb hb hb'

/-- Insertion preserves all adjacent-row column inequalities. -/
theorem chain_insert {x : ℕ} {rows : List (List ℕ)}
    (hv : ValidRows rows) (hx : x ∉ rows.flatten) (hc : List.IsChain RowBelow rows) :
    List.IsChain RowBelow (insert x rows).1 := by
  induction rows generalizing x with
  | nil => simp [insert, List.isChain_cons]
  | cons row rows ih =>
      rcases validRows_cons hv with ⟨hs, ht⟩
      cases hb : bump x row with
      | mk new opt =>
          cases opt with
          | none =>
              rw [insert_cons_none hb]
              rw [List.isChain_cons] at hc ⊢
              refine ⟨?_, hc.2⟩
              intro z hz
              exact rowBelow_bump_above (hc.1 z hz) hb
          | some y =>
              rw [insert_cons_some hb]
              have hy := not_mem_flatten_cons_of_mem_head hv (bump_some_mem_old hb)
              rw [List.isChain_cons]
              refine ⟨?_, ih ht hy hc.tail⟩
              intro z hz
              exact rowBelow_head_insert_some hc hv hx hb hz

/-- The insertion tableau of every duplicate-free run has strictly increasing
columns and weakly decreasing row lengths. -/
theorem chain_run_p {xs : List ℕ} (hx : xs.Nodup) :
    List.IsChain RowBelow (run xs).p := by
  induction xs using List.reverseRecOn with
  | nil => simp [run, emptyState, List.isChain_cons]
  | append_singleton xs x ih =>
      have hx' : x ∉ xs ∧ xs.Nodup := by
        simpa [List.concat_eq_append] using (List.nodup_concat xs x).mp (by
          simpa [List.concat_eq_append] using hx)
      have hmem : x ∉ (run xs).p.flatten := by
        intro h
        exact hx'.1 ((perm_run_p xs).mem_iff.mp h)
      rw [run_concat]
      exact chain_insert (good_run hx'.2).validP hmem (ih hx'.2)


/-- Adding cells to the upper row cannot hurt a column inequality. -/
theorem rowBelow_append_above {a b : List ℕ} (h : RowBelow a b) (t : ℕ) :
    RowBelow (a ++ [t]) b := by
  induction b generalizing a with
  | nil => exact rowBelow_nil_right _
  | cons b bs ih =>
      cases a with
      | nil => simp [RowBelow] at h
      | cons a as =>
          change RowBelow (a :: (as ++ [t])) (b :: bs)
          rw [rowBelow_cons_cons] at h ⊢
          exact ⟨h.1, ih h.2⟩

/-- If the upper row has one more cell, and all its old entries are below `t`,
then `t` may be appended to the lower row. -/
theorem rowBelow_append_below {a b : List ℕ} (h : RowBelow a b)
    (hl : b.length < a.length) (ht : ∀ v ∈ a, v < t) :
    RowBelow a (b ++ [t]) := by
  induction b generalizing a with
  | nil =>
      cases a with
      | nil => simp at hl
      | cons a as =>
          change RowBelow (a :: as) [t]
          rw [rowBelow_cons_cons]
          exact ⟨ht a (by simp), rowBelow_nil_right _⟩
  | cons b bs ih =>
      cases a with
      | nil => simp [RowBelow] at h
      | cons a as =>
          change RowBelow (a :: as) (b :: (bs ++ [t]))
          rw [rowBelow_cons_cons] at h ⊢
          refine ⟨h.1, ih h.2 (by simpa using hl) ?_⟩
          intro v hv
          exact ht v (by simp [hv])

theorem sameShape_cons {pa a : List ℕ} {ps qs : List (List ℕ)}
    (h : SameShape (pa :: ps) (a :: qs)) : pa.length = a.length ∧ SameShape ps qs := by
  simpa [SameShape] using h

/-- Recording a new maximum preserves columns when the insertion tableau has
already certified the new shape. -/
theorem chain_appendAt_of_new_shape {t : ℕ} {r : ℕ} {q p : List (List ℕ)}
    (hq : List.IsChain RowBelow q) (hp : List.IsChain RowBelow p)
    (hs : SameShape p (appendAt r t q)) (hr : r ≤ q.length)
    (ht : ∀ v ∈ q.flatten, v < t) : List.IsChain RowBelow (appendAt r t q) := by
  induction q generalizing r p with
  | nil =>
      have : r = 0 := by simpa using hr
      subst r
      simp [appendAt, List.isChain_cons]
  | cons a qs ih =>
      cases r with
      | zero =>
          simp only [appendAt]
          rw [List.isChain_cons] at hq ⊢
          refine ⟨?_, hq.2⟩
          intro z hz
          exact rowBelow_append_above (hq.1 z hz) t
      | succ r =>
          simp only [appendAt]
          cases p with
          | nil => simp [SameShape, appendAt] at hs
          | cons pa ps =>
              rcases sameShape_cons hs with ⟨hla, hs⟩
              rw [List.isChain_cons] at hp hq ⊢
              have htail : List.IsChain RowBelow (appendAt r t qs) := by
                apply ih hq.2 hp.2 hs (by simpa using hr)
                intro v hv
                exact ht v (by simp [hv])
              refine ⟨?_, htail⟩
              intro z hz
              cases qs with
              | nil =>
                  have hr0 : r = 0 := by simpa using hr
                  subst r
                  simp only [appendAt, List.head?_cons, Option.mem_some_iff] at hz
                  subst z
                  cases ps with
                  | nil => simp [SameShape, appendAt] at hs
                  | cons pb ps =>
                      have hhead := hp.1 pb (by simp)
                      have hlp : pb.length = 1 := by
                        have hs' := sameShape_cons hs
                        simpa using hs'.1
                      have hlen : 0 < a.length := by
                        have hle := RowBelow.length_le hhead
                        omega
                      apply rowBelow_append_below (b := []) (rowBelow_nil_right a)
                      · simpa using hlen
                      · intro v hv
                        exact ht v (by simp [hv])
              | cons b bs =>
                  have hold : RowBelow a b := hq.1 b (by simp)
                  cases r with
                  | zero =>
                      simp only [appendAt, List.head?_cons, Option.mem_some_iff] at hz
                      subst z
                      apply rowBelow_append_below hold
                      · cases ps with
                        | nil => simp [SameShape, appendAt] at hs
                        | cons pb ps =>
                            have hhead := hp.1 pb (by simp)
                            have hle := RowBelow.length_le hhead
                            have hlb : pb.length = (b ++ [t]).length := by
                              have hs' := sameShape_cons hs
                              simpa using hs'.1
                            simp at hlb
                            omega
                      · intro v hv
                        exact ht v (by simp [hv])
                  | succ r =>
                      simp only [appendAt, List.head?_cons, Option.mem_some_iff] at hz
                      subst z
                      exact hold

/-- The recording tableau has the same column chain as the insertion tableau. -/
theorem chain_run_q {xs : List ℕ} (hx : xs.Nodup) :
    List.IsChain RowBelow (run xs).q := by
  induction xs using List.reverseRecOn with
  | nil => simp [run, emptyState, List.isChain_cons]
  | append_singleton xs x ih =>
      have hx' : x ∉ xs ∧ xs.Nodup := by
        simpa [List.concat_eq_append] using (List.nodup_concat xs x).mp (by
          simpa [List.concat_eq_append] using hx)
      rw [run_concat]
      have hg := good_run hx'.2
      have hr : (insert x (run xs).p).2 ≤ (run xs).q.length := by
        rw [← length_eq_of_sameShape hg.sameShape]
        exact insert_le_length x (run xs).p
      change List.IsChain RowBelow
        (appendAt (insert x (run xs).p).2 (run xs).time (run xs).q)
      exact chain_appendAt_of_new_shape (p := (insert x (run xs).p).1)
        (ih hx'.2) (by simpa [run_concat, step] using chain_run_p hx)
        (sameShape_step (x := x) (t := (run xs).time) hg.sameShape) hr hg.timeBound

end LargestTypicalDegrees.RSK
