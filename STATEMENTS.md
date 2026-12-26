# Lean statements · 正式声明

[Proof map · 证明索引](PROOFS.md) · [Targets · 复编目标](check/targets.json)

These are the displayed types printed by Lean 4.8.0 with `#check @name`. Implicit arguments are shown. Dots may hide proof terms. See the definitions and the source for the full statement. The full build compares the text below with a new printout.

以下由 Lean 4.8.0 直接读出。每个名字只列一次。隐式参数展开，省略号可以隐藏证明项。定义的含义和完整依赖须查源码。全量复编时会重新打印并比对全文。

654 names · 36 groups / 654 个名称 · 36 组

[aligned](#aligned) · [average](#average) · [basin](#basin) · [compiled](#compiled) · [edit](#edit) · [example](#example) · [excess](#excess) · [five](#five) · [fivecounts](#fivecounts) · [freight](#freight) · [gap](#gap) · [gateword](#gateword) · [geodesic](#geodesic) · [grid](#grid) · [layout](#layout) · [loop](#loop) · [loopdiam](#loopdiam) · [manhattan](#manhattan) · [mdarray](#mdarray) · [mdcount](#mdcount) · [passage](#passage) · [pattern](#pattern) · [relative](#relative) · [replays](#replays) · [search](#search) · [size](#size) · [slider](#slider) · [spread](#spread) · [square](#square) · [stair](#stair) · [steer](#steer) · [tail](#tail) · [temperature](#temperature) · [torus](#torus) · [transport](#transport) · [uncertain](#uncertain)

## aligned

### SizeGate.Word.Aligned.binary_exact

~~~lean
SizeGate.Word.Aligned.binary_exact : ∀ (d : SizeGate.Word.Kind) (z : SizeGate.Tape),
  SizeGate.Gate (SizeGate.threshold (SizeGate.Word.radius d)) SizeGate.Mode.binary z ↔
    SizeGate.Word.Aligned.Exact (SizeGate.Word.Aligned.quick d SizeGate.Mode.binary z) (2 ^ (66 + List.length z * 4))
~~~

### SizeGate.Word.Aligned.gate

~~~lean
SizeGate.Word.Aligned.gate : ∀ (d : SizeGate.Word.Kind) (t : SizeGate.Mode) (z : SizeGate.Tape) {L : Nat},
  SizeGate.Word.lengthBound d t (List.length z) ≤ L →
    (SizeGate.Gate (SizeGate.threshold (SizeGate.Word.radius d)) t z ↔
      SizeGate.Word.Aligned.Exact (SizeGate.Word.Aligned.quick d t z) L)
~~~

### SizeGate.Word.Aligned.unary_exact

~~~lean
SizeGate.Word.Aligned.unary_exact : ∀ (d : SizeGate.Word.Kind) (z : SizeGate.Tape),
  SizeGate.Gate (SizeGate.threshold (SizeGate.Word.radius d)) SizeGate.Mode.unary z ↔
    SizeGate.Word.Aligned.Exact (SizeGate.Word.Aligned.quick d SizeGate.Mode.unary z)
      ((List.length z + 3) * SizeGate.Word.cap d (List.length z))
~~~

## average

### SampleFlux.expected_MD

~~~lean
@SampleFlux.expected_MD : ∀ {M n : Nat} {A : Nat → SlideCore.Board},
  5 ≤ n →
    SampleFlux.Roster (ExactShift.Regular n) M A →
      3 * SampleFlux.weighted n M A (SampleFlux.rawMD n) + SampleFlux.readers n M A * (2 * n + 3 * (n - 1)) =
        SampleFlux.readers n M A * (2 * n ^ 3)
~~~

### SampleFlux.opt_spec

~~~lean
@SampleFlux.opt_spec : ∀ {n : Nat} {B : SlideCore.Board},
  SampleFlux.wins n B → ∃ p, SlideCore.Finishing.Best n B p (SampleFlux.opt n B)
~~~

### Ticket.Scale.every

~~~lean
Ticket.Scale.every : ∀ (n : Nat),
  5 ≤ n →
    (∃ M B, SampleFlux.Roster (ExactShift.Regular n) M B) ∧
      ∃ u d F, u ^ 17 ≤ n ∧ n < (u + 1) ^ 17 ∧ Ticket.Scale.Control n u d F
~~~

### Ticket.Scale.main

~~~lean
Ticket.Scale.main : ∀ (n : Nat),
  5 ≤ n →
    (∃ M B, SampleFlux.Roster (ExactShift.Regular n) M B) ∧
      ∃ u d F,
        u ^ 17 ≤ n ∧
          n < (u + 1) ^ 17 ∧
            d ^ 17 ≤ Ticket.Scale.C ^ 17 * (n ^ 42 * (n.log2 + 2) ^ 34) ∧
              (∀ (A : SlideCore.Board) (p : SlideCore.Cell),
                  SlideCore.Solvable n A p → SlideCore.Run n A id p (SlideCore.corner n) (F A)) ∧
                ∀ (M : Nat) (B : Nat → SlideCore.Board),
                  SampleFlux.Roster (ExactShift.Regular n) M B →
                    0 < SampleFlux.readers n M B ∧
                      3 * SampleFlux.weighted n M B (SampleFlux.rawMD n) +
                            SampleFlux.readers n M B * (2 * n + 3 * (n - 1)) =
                          SampleFlux.readers n M B * (2 * n ^ 3) ∧
                        SampleFlux.weighted n M B (SampleFlux.rawMD n) ≤ SampleFlux.weighted n M B (SampleFlux.opt n) ∧
                          SampleFlux.weighted n M B (SampleFlux.opt n) ≤ SampleFlux.weighted n M B F ∧
                            SampleFlux.weighted n M B F ≤
                                SampleFlux.weighted n M B (SampleFlux.rawMD n) + SampleFlux.readers n M B * d ∧
                              (Ticket.Scale.factorE u *
                                    SampleFlux.weighted n M B fun A =>
                                      Ticket.indicator (SampleFlux.rawMD n A + d < F A)) ≤
                                  2 * SampleFlux.readers n M B ∧
                                (Ticket.Scale.factorE u *
                                    SampleFlux.weighted n M B fun A =>
                                      Ticket.indicator (SampleFlux.rawMD n A + d < SampleFlux.opt n A)) ≤
                                  2 * SampleFlux.readers n M B
~~~

## basin

### Geo.Basin.Tiny.exact_paths

~~~lean
@Geo.Basin.Tiny.exact_paths : ∀ {n : Nat}, 3 ≤ n → Geo.Basin.Tiny.Count Geo.Basin.Tiny.Solution (Geo.Basin.Tiny.peaks n)
~~~

### Geo.Basin.Tiny.five

~~~lean
@Geo.Basin.Tiny.five : ∀ {scale : Nat},
  0 < scale →
    Geo.Basin.Tiny.Count Geo.Basin.Tiny.nearest 8 ∧
      Geo.Basin.Tiny.Count Geo.Basin.Tiny.summit 20 ∧
        Geo.Basin.Tiny.Count Geo.Basin.Tiny.Solution 20 ∧
          Geo.Basin.Tiny.Count Geo.Basin.Tiny.Interval 198 ∧
            (∀ (k : Nat),
                OptimalSearch.AStar.Tie.Counts (Belt.Reversed.adjacent 5)
                    (OptimalSearch.AStar.Tie.exactH (Parking.RealEdge 5) (Belt.Reversed.rowGoal 5) scale) scale
                    (Geo.Basin.Tiny.tiny 5) (Belt.Reversed.rowGoal 5) 16 k ↔
                  16 ≤ k ∧ k ≤ 197) ∧
              ∀ (k : Nat),
                OptimalSearch.AStar.Tie.GuardCount (Belt.Reversed.adjacent 5)
                    (OptimalSearch.AStar.Tie.exactH (Parking.RealEdge 5) (Belt.Reversed.rowGoal 5) scale) scale
                    (Geo.Basin.Tiny.tiny 5) (Belt.Reversed.rowGoal 5) 16 k ↔
                  16 ≤ k ∧ k ≤ 196
~~~

### Geo.Basin.Tiny.five_discount

~~~lean
@Geo.Basin.Tiny.five_discount : ∀ {scale c0 : Nat},
  0 < scale →
    0 < c0 →
      c0 < scale * 2 →
        ∀ (prune : Bool) (fuel : Nat),
          (c0 ≤ scale →
              ∃ old w l,
                OptimalSearch.IDAStar.run (Belt.Reversed.adjacent 5) (Geo.Basin.Tiny.estimate 5 scale c0) scale
                      (Geo.Basin.Tiny.tiny 5) (Belt.Reversed.rowGoal 5) prune (fuel + 2) =
                    Option.some
                      { goal := w, threshold := scale * 16,
                        last := Option.some { threshold := scale * 16 - c0, log := old }, finalLog := l } ∧
                  old.length = 249 ∧
                    OptimalSearch.cardinal (List.map OptimalSearch.IDAStar.Frame.x old) = 197 ∧
                      w.x = Belt.Reversed.rowGoal 5 ∧ w.g = 16 ∧ l.length = 16 ∧ old.length + l.length = 265) ∧
            (scale < c0 →
              ∃ first old w l,
                OptimalSearch.IDAStar.run (Belt.Reversed.adjacent 5) (Geo.Basin.Tiny.estimate 5 scale c0) scale
                      (Geo.Basin.Tiny.tiny 5) (Belt.Reversed.rowGoal 5) prune (fuel + 3) =
                    Option.some
                      { goal := w, threshold := scale * 16,
                        last := Option.some { threshold := scale * 16 - scale, log := old }, finalLog := l } ∧
                  OptimalSearch.IDAStar.trial (Belt.Reversed.adjacent 5) (Geo.Basin.Tiny.estimate 5 scale c0) scale
                        (Geo.Basin.Tiny.tiny 5) (Belt.Reversed.rowGoal 5) prune (scale * 16 - c0) =
                      OptimalSearch.IDAStar.Result.failed (Option.some (scale * 16 - scale)) first ∧
                    first.length = 229 ∧
                      OptimalSearch.cardinal (List.map OptimalSearch.IDAStar.Frame.x first) = 195 ∧
                        old.length = 249 ∧
                          OptimalSearch.cardinal (List.map OptimalSearch.IDAStar.Frame.x old) = 197 ∧
                            w.x = Belt.Reversed.rowGoal 5 ∧
                              w.g = 16 ∧ l.length = 16 ∧ first.length + old.length + l.length = 494)
~~~

### Geo.Basin.Tiny.graph_discount

~~~lean
@Geo.Basin.Tiny.graph_discount : ∀ {n k scale c0 : Nat},
  3 ≤ n →
    0 < scale →
      0 < c0 →
        c0 < scale * 2 →
          ∀ {st : OptimalSearch.AStar.State (Belt.Reversed.Normal n)}
            {v : OptimalSearch.AStar.Node (Belt.Reversed.Normal n)},
            OptimalSearch.AStar.PrefixRun (Belt.Reversed.adjacent n) (Geo.Basin.Tiny.estimate n scale c0) scale
                (Geo.Basin.Tiny.tiny n) (Belt.Reversed.rowGoal n) k st →
              OptimalSearch.AStar.Minimum (Geo.Basin.Tiny.estimate n scale c0) scale st.queue v →
                v.x = Belt.Reversed.rowGoal n →
                  k + 1 = Geo.Basin.Tiny.boards n ∧
                    OptimalSearch.Distinct (List.map OptimalSearch.AStar.Node.x st.history) ∧
                      ∀ (x : Belt.Reversed.Normal n),
                        x ∈ List.map OptimalSearch.AStar.Node.x st.history ↔
                          Geo.Basin.Tiny.Interval x ∧ x ≠ Belt.Reversed.rowGoal n
~~~

### Geo.Basin.Tiny.last_rounds

~~~lean
@Geo.Basin.Tiny.last_rounds : ∀ {n scale c0 : Nat} {next : Belt.Reversed.Normal n → List (Belt.Reversed.Normal n)},
  3 ≤ n →
    0 < scale →
      OptimalSearch.Enumerates (Parking.RealEdge n) next →
        (∀ (x : Belt.Reversed.Normal n), OptimalSearch.Distinct (next x)) →
          0 < c0 →
            c0 < scale * 2 →
              ∀ (prune : Bool),
                ∃ old w l,
                  OptimalSearch.IDAStar.trial next (Geo.Basin.Tiny.estimate n scale c0) scale (Geo.Basin.Tiny.tiny n)
                        (Belt.Reversed.rowGoal n) prune (scale * (4 * n - 4) - Min.min scale c0) =
                      OptimalSearch.IDAStar.Result.failed (Option.some (scale * (4 * n - 4))) old ∧
                    OptimalSearch.IDAStar.trial next (Geo.Basin.Tiny.estimate n scale c0) scale (Geo.Basin.Tiny.tiny n)
                          (Belt.Reversed.rowGoal n) prune (scale * (4 * n - 4)) =
                        OptimalSearch.IDAStar.Result.solved w l ∧
                      old.length = Geo.Basin.Tiny.prefixes n ∧
                        OptimalSearch.cardinal (List.map OptimalSearch.IDAStar.Frame.x old) + 1 =
                            Geo.Basin.Tiny.boards n ∧
                          OptimalSearch.IDAStar.Perfect.Route (Parking.RealEdge n)
                              (OptimalSearch.IDAStar.root (Geo.Basin.Tiny.tiny n)) l w ∧
                            w.x = Belt.Reversed.rowGoal n ∧
                              w.g = 4 * n - 4 ∧
                                l.length = 4 * n - 4 ∧ OptimalSearch.Distinct (List.map OptimalSearch.IDAStar.Frame.x l)
~~~

### Geo.Basin.Tiny.three_rounds

~~~lean
@Geo.Basin.Tiny.three_rounds : ∀ {n scale c0 : Nat} {next : Belt.Reversed.Normal n → List (Belt.Reversed.Normal n)},
  3 ≤ n →
    0 < scale →
      OptimalSearch.Enumerates (Parking.RealEdge n) next →
        (∀ (x : Belt.Reversed.Normal n), OptimalSearch.Distinct (next x)) →
          scale < c0 →
            c0 < scale * 2 →
              ∀ (prune : Bool) (fuel : Nat),
                ∃ first old w l,
                  OptimalSearch.IDAStar.run next (Geo.Basin.Tiny.estimate n scale c0) scale (Geo.Basin.Tiny.tiny n)
                        (Belt.Reversed.rowGoal n) prune (fuel + 3) =
                      Option.some
                        { goal := w, threshold := scale * (4 * n - 4),
                          last := Option.some { threshold := scale * (4 * n - 4) - scale, log := old },
                          finalLog := l } ∧
                    OptimalSearch.IDAStar.run next (Geo.Basin.Tiny.estimate n scale c0) scale (Geo.Basin.Tiny.tiny n)
                          (Belt.Reversed.rowGoal n) prune 2 =
                        Option.none ∧
                      OptimalSearch.IDAStar.trial next (Geo.Basin.Tiny.estimate n scale c0) scale
                            (Geo.Basin.Tiny.tiny n) (Belt.Reversed.rowGoal n) prune (scale * (4 * n - 4) - c0) =
                          OptimalSearch.IDAStar.Result.failed (Option.some (scale * (4 * n - 4) - scale)) first ∧
                        first.length = Geo.Basin.Tiny.shortCount n ∧
                          OptimalSearch.cardinal (List.map OptimalSearch.IDAStar.Frame.x first) + 3 =
                              Geo.Basin.Tiny.boards n ∧
                            old.length = Geo.Basin.Tiny.prefixes n ∧
                              OptimalSearch.cardinal (List.map OptimalSearch.IDAStar.Frame.x old) + 1 =
                                  Geo.Basin.Tiny.boards n ∧
                                OptimalSearch.IDAStar.Perfect.Route (Parking.RealEdge n)
                                    (OptimalSearch.IDAStar.root (Geo.Basin.Tiny.tiny n)) l w ∧
                                  w.x = Belt.Reversed.rowGoal n ∧
                                    w.g = 4 * n - 4 ∧
                                      l.length = 4 * n - 4 ∧
                                        OptimalSearch.Distinct (List.map OptimalSearch.IDAStar.Frame.x l)
~~~

### Geo.Basin.Tiny.two_rounds

~~~lean
@Geo.Basin.Tiny.two_rounds : ∀ {n scale c0 : Nat} {next : Belt.Reversed.Normal n → List (Belt.Reversed.Normal n)},
  3 ≤ n →
    0 < scale →
      OptimalSearch.Enumerates (Parking.RealEdge n) next →
        (∀ (x : Belt.Reversed.Normal n), OptimalSearch.Distinct (next x)) →
          0 < c0 →
            c0 ≤ scale →
              ∀ (prune : Bool) (fuel : Nat),
                ∃ old w l,
                  OptimalSearch.IDAStar.run next (Geo.Basin.Tiny.estimate n scale c0) scale (Geo.Basin.Tiny.tiny n)
                        (Belt.Reversed.rowGoal n) prune (fuel + 2) =
                      Option.some
                        { goal := w, threshold := scale * (4 * n - 4),
                          last := Option.some { threshold := scale * (4 * n - 4) - c0, log := old }, finalLog := l } ∧
                    OptimalSearch.IDAStar.run next (Geo.Basin.Tiny.estimate n scale c0) scale (Geo.Basin.Tiny.tiny n)
                          (Belt.Reversed.rowGoal n) prune 1 =
                        Option.none ∧
                      old.length = Geo.Basin.Tiny.prefixes n ∧
                        OptimalSearch.cardinal (List.map OptimalSearch.IDAStar.Frame.x old) + 1 =
                            Geo.Basin.Tiny.boards n ∧
                          OptimalSearch.IDAStar.Perfect.Route (Parking.RealEdge n)
                              (OptimalSearch.IDAStar.root (Geo.Basin.Tiny.tiny n)) l w ∧
                            w.x = Belt.Reversed.rowGoal n ∧
                              w.g = 4 * n - 4 ∧
                                l.length = 4 * n - 4 ∧ OptimalSearch.Distinct (List.map OptimalSearch.IDAStar.Frame.x l)
~~~

## compiled

### AIG.Frame.blueprint

~~~lean
@AIG.Frame.blueprint : {I G : Type} →
  [inst : DecidableEq I] →
    [inst_1 : DecidableEq G] →
      (d : AIG.Circuit I G) →
        (is : DirectedTRVB.Enum I) → (gs : DirectedTRVB.Enum G) → (z : I) → AIG.Frame.Blueprint d is gs z
~~~

### TileNet.Formula.certified

~~~lean
@TileNet.Formula.certified : ∀ {I : Type} [inst : DecidableEq I] (q : PuzzleLogic.Form I),
  (TileNet.Formula.puzzle q).n ≤ TileNet.Formula.fourth q.size ∧ TileNet.Formula.Output q (TileNet.Formula.puzzle q)
~~~

### TileNet.Formula.guarantee

~~~lean
@TileNet.Formula.guarantee : ∀ {I : Type} [inst : DecidableEq I] (q : PuzzleLogic.Form I),
  let r := (TileNet.Formula.puzzle q).restore;
  TileNet.Frame.Witness r.blank r.board r.path (∃ x, PuzzleLogic.sat q x) ∧
    ∀ (i : Physical.Pos r.n), TileCharge.MD (Physical.emb (r.board i)) (Physical.emb i) ≤ 2
~~~

### TileNet.Formula.puzzle

~~~lean
@TileNet.Formula.puzzle : {I : Type} → [inst : DecidableEq I] → PuzzleLogic.Form I → TileNet.Frame.Record
~~~

### TileNet.Formula.result

~~~lean
@TileNet.Formula.result : ∀ {I : Type} [inst : DecidableEq I] (q : PuzzleLogic.Form I),
  let r := (TileNet.Formula.puzzle q).restore;
  (PuzzleLogic.Within (PuzzleLogic.ordinary r.blank) r.board (r.path.length - 2) ↔ ∃ x, PuzzleLogic.sat q x) ∧
    (PuzzleLogic.Exact (PuzzleLogic.ordinary r.blank) r.board (r.path.length - 2) ↔ ∃ x, PuzzleLogic.sat q x) ∧
      (PuzzleLogic.Optimal (PuzzleLogic.ordinary r.blank) r.board r.path ↔ ¬∃ x, PuzzleLogic.sat q x)
~~~

## edit

### Grid.Duo.Middle.Edition.diagonals

~~~lean
@Grid.Duo.Middle.Edition.diagonals : ∀ {B : Type} {q d : Nat} {hd : 1 ≤ d} {G : Grid.Duo.Middle.Edition.Graph B}
  {A C : B} {u v : Grid.Duo.Middle.Code q d} (T : Grid.Duo.Middle.Edition.Chart G q hd),
  T.shows u A →
    T.shows v C →
      (Grid.Duo.Middle.Edition.Stretch G A C ↔
        ∃ x y,
          Grid.Duo.Middle.Edition.Across u v x y ∧
            Grid.Duo.Middle.Edition.Missing T x ∧ Grid.Duo.Middle.Edition.Missing T y)
~~~

### Grid.Duo.Middle.Edition.distance_rule

~~~lean
@Grid.Duo.Middle.Edition.distance_rule : ∀ {B : Type} {q d : Nat} {hd : 1 ≤ d} {G : Grid.Duo.Middle.Edition.Graph B}
  {A C : B} {u v : Grid.Duo.Middle.Code q d} (T : Grid.Duo.Middle.Edition.Chart G q hd),
  T.shows u A →
    T.shows v C →
      G.ok A →
        G.ok C →
          3 ≤ Grid.Duo.Middle.width q d →
            Grid.Duo.Middle.Edition.Shortest G A C (SwitchCost.distance u v) ∨
              d = 1 ∧
                SwitchCost.distance u v = 2 ∧
                  Grid.Duo.Middle.Edition.Stretch G A C ∧ Grid.Duo.Middle.Edition.Shortest G A C 4
~~~

### Grid.Duo.Middle.Edition.edges

~~~lean
@Grid.Duo.Middle.Edition.edges : ∀ {B : Type} {q : Nat} {G : Grid.Duo.Middle.Edition.Graph B}
  (T : Grid.Duo.Middle.Edition.Chart G q Grid.Duo.Middle.Small.once) (Z : SwitchCost.Bits q → Prop),
  Grid.Duo.Middle.Edition.CenterRule T Z →
    3 ≤ Grid.Duo.Middle.width q 1 →
      (Grid.Duo.Middle.Edition.Straight G ↔ ¬∃ x y, SwitchCost.distance x y = 1 ∧ ¬Z x ∧ ¬Z y)
~~~

### Grid.Duo.Middle.Edition.geometry

~~~lean
@Grid.Duo.Middle.Edition.geometry : ∀ {B : Type} {q d : Nat} {hd : 1 ≤ d} {G : Grid.Duo.Middle.Edition.Graph B}
  {A C : B} (T : Grid.Duo.Middle.Edition.Chart G q hd),
  3 ≤ Grid.Duo.Middle.width q d →
    T.shows (PuzzleLogic.zeros (Grid.Duo.Middle.width q d)) A →
      T.shows (PuzzleLogic.ones (Grid.Duo.Middle.width q d)) C →
        Grid.Duo.Middle.Edition.Shortest G A C (Grid.Duo.Middle.width q d) ∧
          ∀ (X Y : B),
            G.ok X →
              G.ok Y →
                ∃ t k,
                  G.differs X Y (3 * t) ∧
                    Grid.Duo.Middle.Edition.Shortest G X Y k ∧
                      k ≤ Grid.Duo.Middle.width q d ∧
                        (k = t ∨ d = 1 ∧ t = 2 ∧ k = 4 ∧ Grid.Duo.Middle.Edition.Stretch G X Y)
~~~

### Grid.Duo.Middle.Edition.loop_gap

~~~lean
@Grid.Duo.Middle.Edition.loop_gap : ∀ {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    let G := Grid.Duo.Middle.Edition.loopGraph (LoopLock.Quant.EditPad.pad cs 0 2) 2 1;
    let A := Grid.Duo.Middle.Edition.loopFace (LoopLock.Quant.EditPad.pad cs 0 2) Grid.Duo.Middle.Four.startWord;
    let C := Grid.Duo.Middle.Edition.loopFace (LoopLock.Quant.EditPad.pad cs 0 2) Grid.Duo.Middle.Four.endWord;
    let Z := ∃ a, LoopLock.Quant.Valid cs a;
    G.ok A ∧
      G.ok C ∧
        G.differs A C 6 ∧
          (Grid.Duo.Middle.Edition.ShortPair G A C ↔ Z) ∧
            (Grid.Duo.Middle.Edition.Shortest G A C 2 ↔ Z) ∧ (Grid.Duo.Middle.Edition.Shortest G A C 4 ↔ ¬Z)
~~~

### Grid.Duo.Middle.Edition.loop_universal

~~~lean
@Grid.Duo.Middle.Edition.loop_universal : ∀ {q : Nat} {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    1 ≤ q →
      (Grid.Duo.Middle.Edition.Straight
          (Grid.Duo.Middle.Edition.loopGraph (LoopLock.Quant.EditPad.pad cs q 1) (q + 1) 1) ↔
        ∀ (x : SwitchCost.Bits q), LoopLock.Quant.Accept cs x)
~~~

### Grid.Duo.Middle.Edition.opposite_unique

~~~lean
@Grid.Duo.Middle.Edition.opposite_unique : ∀ {q d : Nat} {u v x y : Grid.Duo.Middle.Code q d},
  Grid.Duo.Middle.Edition.Across u v x y →
    ∀ {s t : Grid.Duo.Middle.Code q d}, Grid.Duo.Middle.Edition.Across u v s t → s = x ∧ t = y ∨ s = y ∧ t = x
~~~

### Grid.Duo.Middle.Edition.slide_gap

~~~lean
@Grid.Duo.Middle.Edition.slide_gap : ∀ {r : Nat} (g : PuzzleLogic.Form (Fin r)),
  let G := Grid.Duo.Middle.Edition.slideGraph (Grid.Duo.Middle.Four.lift g) Grid.Duo.Middle.Small.once;
  let A := Grid.Duo.Middle.Four.leftBoard g;
  let C := Grid.Duo.Middle.Four.rightBoard g;
  G.ok A ∧
    G.ok C ∧
      G.differs A C 6 ∧
        (Grid.Duo.Middle.Edition.ShortPair G A C ↔ Grid.Duo.Middle.Four.SAT g) ∧
          (Grid.Duo.Middle.Edition.Shortest G A C 2 ↔ Grid.Duo.Middle.Four.SAT g) ∧
            (Grid.Duo.Middle.Edition.Shortest G A C 4 ↔ ¬Grid.Duo.Middle.Four.SAT g)
~~~

### Grid.Duo.Middle.Edition.slide_universal

~~~lean
@Grid.Duo.Middle.Edition.slide_universal : ∀ {q r : Nat} (f : PuzzleLogic.Statement q (Fin r)),
  1 ≤ q →
    (Grid.Duo.Middle.Edition.Straight
        (Grid.Duo.Middle.Edition.slideGraph (Grid.Duo.Middle.Edition.addBit f) Grid.Duo.Middle.Small.once) ↔
      Grid.Duo.Yes f)
~~~

### Grid.Duo.Middle.Four.costs_two

~~~lean
@Grid.Duo.Middle.Four.costs_two : ∀ {r : Nat} (g : PuzzleLogic.Form (Fin r)),
  Grid.Duo.Middle.CheapEdits (Grid.Duo.Middle.Four.lift g) Grid.Duo.Middle.Small.once Grid.Duo.Middle.Four.startWord
      Grid.Duo.Middle.Four.endWord 2 ↔
    Grid.Duo.Middle.Four.SAT g
~~~

### Grid.Duo.Middle.Four.shortest

~~~lean
@Grid.Duo.Middle.Four.shortest : ∀ {r : Nat} (g : PuzzleLogic.Form (Fin r)),
  (Grid.Duo.Middle.Four.Length g 2 ↔ Grid.Duo.Middle.Four.SAT g) ∧
    (Grid.Duo.Middle.Four.Length g 4 ↔ ¬Grid.Duo.Middle.Four.SAT g)
~~~

### Grid.Duo.Middle.board_count

~~~lean
@Grid.Duo.Middle.board_count : ∀ {q r d : Nat} (f : PuzzleLogic.Statement q (Fin r)) (hd : 1 ≤ d),
  let o := Grid.Duo.Middle.offer f hd;
  PuzzleLogic.Number o.fill (2 ^ (2 * d * q)) ∧ PuzzleLogic.Number (fun i => o.left i ≠ o.right i) (6 * d * q)
~~~

### Grid.Duo.Middle.center_solution

~~~lean
@Grid.Duo.Middle.center_solution : ∀ {q r d : Nat} (f : PuzzleLogic.Statement q (Fin r)) (hq : 1 ≤ q) (hd : 1 ≤ d)
  (x : SwitchCost.Bits q),
  let o := Grid.Duo.Middle.offer f hd;
  let qs := Grid.Duo.Middle.route f hq hd (Grid.Duo.Middle.center d x);
  o.rule.valid (Grid.Duo.Middle.encoded f hd x) qs ∧
    qs.length = o.K + 2 ∧ (PuzzleLogic.Optimal o.rule (Grid.Duo.Middle.encoded f hd x) qs ↔ Grid.Duo.NoAnswer f x)
~~~

### Grid.Duo.Middle.central

~~~lean
@Grid.Duo.Middle.central : ∀ {q : Nat} (d : Nat) (x : SwitchCost.Bits q) (b : Bool),
  (SwitchCost.distance (Grid.Duo.Middle.center d x) fun x => b) = d * q
~~~

### Grid.Duo.Middle.central_high

~~~lean
@Grid.Duo.Middle.central_high : ∀ {q r d : Nat} (f : PuzzleLogic.Statement q (Fin r)),
  1 ≤ q →
    ∀ (hd : 1 ≤ d) {A : Physical.Board (Grid.Duo.Middle.offer f hd).n},
      Grid.Duo.Middle.high f hd A →
        PuzzleLogic.Number (fun i => A i ≠ (Grid.Duo.Middle.offer f hd).left i) (3 * d * q) ∧
          PuzzleLogic.Number (fun i => A i ≠ (Grid.Duo.Middle.offer f hd).right i) (3 * d * q)
~~~

### Grid.Duo.Middle.geometry

~~~lean
@Grid.Duo.Middle.geometry : ∀ {q r d : Nat} (f : PuzzleLogic.Statement q (Fin r)),
  1 ≤ q →
    ∀ (hd : 1 ≤ d),
      3 ≤ Grid.Duo.Middle.width q d →
        let o := Grid.Duo.Middle.offer f hd;
        (∀ (A B : Physical.Pos o.n → Physical.Pos o.n),
            o.fill A →
              o.fill B →
                PuzzleLogic.Exact o.rule A o.K →
                  PuzzleLogic.Exact o.rule B o.K →
                    ∃ t k,
                      PuzzleLogic.Number (fun i => A i ≠ B i) (3 * t) ∧
                        k ≤ Grid.Duo.Middle.width q d ∧
                          Grid.Duo.Middle.Edits o o.K A B k ∧
                            (∀ (j : Nat), Grid.Duo.Middle.Edits o o.K A B j → k ≤ j) ∧ (k = t ∨ t = 2 ∧ k = 4)) ∧
          Grid.Duo.Middle.Edits o o.K o.left o.right (Grid.Duo.Middle.width q d) ∧
            ∀ (L j : Nat), Grid.Duo.Middle.Edits o L o.left o.right j → Grid.Duo.Middle.width q d ≤ j
~~~

### Grid.Duo.Middle.isometric

~~~lean
@Grid.Duo.Middle.isometric : ∀ {q r d : Nat} (f : PuzzleLogic.Statement q (Fin r)),
  1 ≤ q →
    ∀ (hd : 1 ≤ d),
      2 ≤ d →
        ∀ {A B : Physical.Board (Grid.Duo.Middle.offer f hd).n},
          (Grid.Duo.Middle.offer f hd).fill A →
            (Grid.Duo.Middle.offer f hd).fill B →
              PuzzleLogic.Exact (Grid.Duo.Middle.offer f hd).rule A (Grid.Duo.Middle.offer f hd).K →
                PuzzleLogic.Exact (Grid.Duo.Middle.offer f hd).rule B (Grid.Duo.Middle.offer f hd).K →
                  ∃ k,
                    k ≤ Grid.Duo.Middle.width q d ∧
                      PuzzleLogic.Number (fun i => A i ≠ B i) (3 * k) ∧
                        Grid.Duo.Middle.Edits (Grid.Duo.Middle.offer f hd) (Grid.Duo.Middle.offer f hd).K A B k ∧
                          ∀ (L j : Nat), Grid.Duo.Middle.Edits (Grid.Duo.Middle.offer f hd) L A B j → k ≤ j
~~~

### Grid.Duo.Middle.realization

~~~lean
@Grid.Duo.Middle.realization : ∀ {q r d : Nat} (f : PuzzleLogic.Statement q (Fin r)),
  1 ≤ q →
    ∀ (hd : 1 ≤ d),
      let o := Grid.Duo.Middle.offer f hd;
      let M := Grid.Duo.Middle.width q d;
      M = 2 * d * q ∧
        (Grid.Duo.Middle.formula f hd).size = PuzzleLogic.Form.size f + 4 * M + 10 ∧
          o.n ≤ Grid.degreeFive M r (PuzzleLogic.Form.size f + 4 * M + 10) ∧
            o.Legal M ∧
              Grid.Duo.Single o ∧
                (PuzzleLogic.Exact o.rule o.left o.K ∧ PuzzleLogic.Exact o.rule o.right o.K) ∧
                  (PuzzleLogic.WorstLE o.rule o.fill o.K ↔ Grid.Duo.Yes f) ∧
                    (∀ (k : Nat),
                        PuzzleLogic.Number (Grid.Duo.Middle.high f hd) k ↔ PuzzleLogic.Number (Grid.Duo.NoAnswer f) k) ∧
                      (∀ (A : Physical.Board (Grid.Duo.Middle.offer f hd).n),
                          Grid.Duo.Middle.high f hd A ↔
                            ∃ x, Grid.Duo.NoAnswer f x ∧ Grid.Duo.Middle.encoded f hd x = A) ∧
                        (∀ (A : Physical.Board (Grid.Duo.Middle.offer f hd).n),
                            Grid.Duo.Middle.high f hd A →
                              PuzzleLogic.Number (fun i => A i ≠ o.left i) (3 * d * q) ∧
                                PuzzleLogic.Number (fun i => A i ≠ o.right i) (3 * d * q)) ∧
                          ∀ (A B : Physical.Board (Grid.Duo.Middle.offer f hd).n),
                            Grid.Duo.Middle.high f hd A →
                              Grid.Duo.Middle.high f hd B →
                                A ≠ B → ∃ k, 6 * d ≤ k ∧ PuzzleLogic.Number (fun i => A i ≠ B i) k
~~~

### Grid.Duo.Middle.route_ok

~~~lean
@Grid.Duo.Middle.route_ok : ∀ {q r d : Nat} (f : PuzzleLogic.Statement q (Fin r)) (hq : 1 ≤ q) (hd : 1 ≤ d)
  (w : Grid.Duo.Middle.Code q d),
  let o := Grid.Duo.Middle.offer f hd;
  let qs := Grid.Duo.Middle.route f hq hd w;
  o.rule.valid (Grid.Duo.Middle.plate f hd w) qs ∧
    (qs.length = o.K + if Grid.Duo.Middle.flag hd w = Bool.true then 2 else 0) ∧
      PuzzleLogic.OnlySide o.blank qs Bool.false
~~~

### Grid.Duo.Middle.separated_high

~~~lean
@Grid.Duo.Middle.separated_high : ∀ {q r d : Nat} (f : PuzzleLogic.Statement q (Fin r)),
  1 ≤ q →
    ∀ (hd : 1 ≤ d) {A B : Physical.Board (Grid.Duo.Middle.offer f hd).n},
      Grid.Duo.Middle.high f hd A →
        Grid.Duo.Middle.high f hd B → A ≠ B → ∃ k, 6 * d ≤ k ∧ PuzzleLogic.Number (fun i => A i ≠ B i) k
~~~

### Grid.Duo.Middle.separation

~~~lean
@Grid.Duo.Middle.separation : ∀ {q : Nat} (d : Nat) (x y : SwitchCost.Bits q),
  SwitchCost.distance (Grid.Duo.Middle.center d x) (Grid.Duo.Middle.center d y) = 2 * d * SwitchCost.distance x y
~~~

### Grid.Duo.Middle.tally

~~~lean
@Grid.Duo.Middle.tally : ∀ {q r d : Nat} (f : PuzzleLogic.Statement q (Fin r)),
  1 ≤ q →
    ∀ (hd : 1 ≤ d) (k : Nat),
      PuzzleLogic.Number (Grid.Duo.Middle.high f hd) k ↔ PuzzleLogic.Number (Grid.Duo.NoAnswer f) k
~~~

### Grid.Duo.Middle.witnessed

~~~lean
@Grid.Duo.Middle.witnessed : ∀ {q r d : Nat} (f : PuzzleLogic.Statement q (Fin r)) (hd : 1 ≤ d) (x : SwitchCost.Bits q)
  (y : SwitchCost.Bits r),
  PuzzleLogic.Holds f x y →
    let o := Grid.Duo.Middle.offer f hd;
    let qs :=
      Grid.directPath (Grid.Duo.Middle.formula f hd) (Grid.Duo.Middle.center d x) (Grid.Duo.Middle.center d x)
        (Bool.true, y);
    o.rule.valid (Grid.Duo.Middle.encoded f hd x) qs ∧ qs.length = o.K ∧ PuzzleLogic.OnlySide o.blank qs Bool.true
~~~

### Grid.Duo.Middle.worst

~~~lean
@Grid.Duo.Middle.worst : ∀ {q r d : Nat} (f : PuzzleLogic.Statement q (Fin r)),
  1 ≤ q →
    ∀ (hd : 1 ≤ d),
      let o := Grid.Duo.Middle.offer f hd;
      PuzzleLogic.WorstLE o.rule o.fill o.K ↔ Grid.Duo.Yes f
~~~

### LoopLock.Audit.forced_parity

~~~lean
@LoopLock.Audit.forced_parity : ∀ {I : Type} {G : LoopLock.Family.Net I} {x : I → Bool} {w : LoopLock.Word},
  G.Sound →
    G.light →
      LoopLock.Legal G.wideSide w →
        LoopLock.Reaches G.wideSide (G.wideBoard x) w →
          ↑(List.length w) + 1 < G.wideSide → ↑(List.length w) % 2 = G.K % 2
~~~

### LoopLock.Audit.length_test

~~~lean
@LoopLock.Audit.length_test : ∀ {cs : LoopLock.SAT.Raw} {q : Nat},
  LoopLock.SAT.Three cs →
    ∀ (x : Fin q → Bool),
      LoopLock.Audit.AtLength (LoopLock.Quant.sideN cs q) (LoopLock.Quant.drawn cs q x) (LoopLock.Quant.budgetK cs q) ↔
        LoopLock.Quant.Accept cs x
~~~

### LoopLock.Audit.possible_iff

~~~lean
@LoopLock.Audit.possible_iff : ∀ {n : Int},
  0 < n → ∀ (A : LoopLock.Board), LoopLock.Odd.Possible n A ↔ ∃ w, LoopLock.Legal n w ∧ LoopLock.Reaches n A w
~~~

### LoopLock.Audit.short_decode

~~~lean
@LoopLock.Audit.short_decode : ∀ {A : LoopLock.Board} {w : LoopLock.Word} {cs : LoopLock.SAT.Raw} {q : Nat}
  {x : Fin q → Bool},
  LoopLock.SAT.Three cs →
    LoopLock.Quant.Shows cs x A →
      LoopLock.Legal (LoopLock.Quant.sideN cs q) w →
        LoopLock.Reaches (LoopLock.Quant.sideN cs q) A w →
          ↑(List.length w) < LoopLock.Quant.budgetK cs q + 2 →
            ↑(List.length w) = LoopLock.Quant.budgetK cs q ∧
              LoopLock.Hamiltonian (LoopLock.Quant.net cs q).vs ((LoopLock.Quant.net cs q).edges x) ∧
                LoopLock.Quant.Accept cs x
~~~

### LoopLock.Audit.short_list

~~~lean
@LoopLock.Audit.short_list : ∀ {cs : LoopLock.SAT.Raw} {q : Nat} {l : List LoopLock.Cell},
  LoopLock.SAT.Three cs →
    LoopLock.Quant.printed cs q l →
      ∃ x,
        LoopLock.Quant.drawn cs q x = l ∧
          (∀ (y : Fin q → Bool), LoopLock.Quant.drawn cs q y = l → x = y) ∧
            LoopLock.Audit.AtLength (LoopLock.Quant.sideN cs q) l (LoopLock.Quant.budgetK cs q + 2) ∧
              (∀ (w : LoopLock.Word),
                  LoopLock.Legal (LoopLock.Quant.sideN cs q) w →
                    LoopLock.Audit.arrival (LoopLock.Quant.sideN cs q) w = l →
                      ↑(List.length w) < LoopLock.Quant.budgetK cs q + 2 →
                        ↑(List.length w) = LoopLock.Quant.budgetK cs q ∧
                          LoopLock.Hamiltonian (LoopLock.Quant.net cs q).vs ((LoopLock.Quant.net cs q).edges x) ∧
                            LoopLock.Quant.Accept cs x) ∧
                ∀ (d : Int),
                  d + 1 < LoopLock.Quant.sideN cs q →
                    (LoopLock.Audit.AtLength (LoopLock.Quant.sideN cs q) l d ↔
                      d % 2 = LoopLock.Quant.budgetK cs q % 2 ∧
                        (LoopLock.Quant.budgetK cs q + 2 ≤ d ∨
                          d = LoopLock.Quant.budgetK cs q ∧ LoopLock.Quant.Accept cs x))
~~~

### LoopLock.Audit.spectrum

~~~lean
@LoopLock.Audit.spectrum : ∀ {d : Int} {A : LoopLock.Board} {cs : LoopLock.SAT.Raw} {q : Nat} {x : Fin q → Bool},
  LoopLock.SAT.Three cs →
    LoopLock.Quant.Shows cs x A →
      d + 1 < LoopLock.Quant.sideN cs q →
        ((∃ w, LoopLock.Quant.Wins (LoopLock.Quant.sideN cs q) d A w) ↔
          d % 2 = LoopLock.Quant.budgetK cs q % 2 ∧
            (LoopLock.Quant.budgetK cs q + 2 ≤ d ∨ d = LoopLock.Quant.budgetK cs q ∧ LoopLock.Quant.Accept cs x))
~~~

### LoopLock.Audit.worst_all

~~~lean
@LoopLock.Audit.worst_all : ∀ {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    ∀ (q : Nat) (d : Int),
      LoopLock.Tables.Worst (LoopLock.Quant.sideN cs q) (LoopLock.Quant.table cs q (LoopLock.Choice.off (Fin q)))
          (LoopLock.Quant.table cs q (LoopLock.Choice.on (Fin q))) d ↔
        LoopLock.Quant.budgetK cs q + 2 ≤ d ∨
          LoopLock.Quant.budgetK cs q ≤ d ∧ ∀ (x : Fin q → Bool), LoopLock.Quant.Accept cs x
~~~

### LoopLock.EvenWitness.counterexample

~~~lean
LoopLock.EvenWitness.counterexample : LoopLock.BoardPerm 4 id ∧
  LoopLock.BoardPerm 4 LoopLock.EvenWitness.exchange ∧
    (∀ (A : LoopLock.Board), LoopLock.Choice.Both 4 id LoopLock.EvenWitness.exchange A → LoopLock.Odd.Possible 4 A) ∧
      PuzzleLogic.Number (LoopLock.Odd.Completions 4 id LoopLock.EvenWitness.exchange) (2 ^ 1) ∧
        LoopLock.ThreeWay.differences 4 id LoopLock.EvenWitness.exchange = 2 ∧
          ¬∃ k,
              ∀ (A : LoopLock.Board),
                LoopLock.Choice.Both 4 id LoopLock.EvenWitness.exchange A → LoopLock.Odd.HasParity 4 k A
~~~

### LoopLock.Odd.same_parity_minimum

~~~lean
@LoopLock.Odd.same_parity_minimum : ∀ {n : Int} {U V : LoopLock.Board} {k : Nat},
  0 < n →
    LoopLock.BoardPerm n U →
      LoopLock.BoardPerm n V →
        (∀ (A : LoopLock.Board), LoopLock.Choice.Both n U V A → LoopLock.Odd.HasParity n k A) →
          ∀ {m : Nat},
            PuzzleLogic.Number (LoopLock.Odd.Completions n U V) (2 ^ m) → 3 * m ≤ LoopLock.ThreeWay.differences n U V
~~~

### LoopLock.Quant.Program.fromBits_ok

~~~lean
@LoopLock.Quant.Program.fromBits_ok : ∀ {q : Nat} {cs : LoopLock.SAT.Raw} {d : Nat},
  LoopLock.SAT.Three cs →
    1 ≤ d →
      ∀ {y : LoopLock.Quant.Guard.Word (LoopLock.Quant.Middle.dim q d)},
        ¬LoopLock.Quant.Middle.Matches y →
          LoopLock.Quant.Program.LegalLength (LoopLock.Quant.Middle.wrap cs q d) y
            (LoopLock.Quant.Program.fromBits cs y) 0
~~~

### LoopLock.Quant.Program.make_eq

~~~lean
LoopLock.Quant.Program.make_eq : ∀ (cs : LoopLock.SAT.Raw) (q : Nat),
  LoopLock.Quant.Program.make cs q = LoopLock.Quant.net cs q
~~~

### LoopLock.Quant.Program.reads

~~~lean
@LoopLock.Quant.Program.reads : ∀ {I : Type} (G : LoopLock.Family.Net I) (x : I → Bool) {pi : List Int},
  LoopLock.distinct G.vs →
    LoopLock.Order G.vs pi →
      LoopLock.Quant.Program.tally G x pi =
        (LoopLock.Quant.Program.quick G x pi, (G.vs.length + 1) * G.size + G.vs.length * G.vs.length)
~~~

### LoopLock.Quant.Program.reads_bound

~~~lean
@LoopLock.Quant.Program.reads_bound : ∀ {I : Type} {G : LoopLock.Family.Net I},
  G.Sound →
    ∀ (x : I → Bool) {pi : List Int},
      LoopLock.Order G.vs pi →
        let n := G.vs.length;
        n * n ≤ (LoopLock.Quant.Program.tally G x pi).snd ∧
          (LoopLock.Quant.Program.tally G x pi).snd ≤ 4 * (n * n) + 3 * n
~~~

## example

### GuideFour.both

~~~lean
@GuideFour.both : ∀ {digits k : Nat} {p : SlideCore.Cell} (qs : List SlideCore.Cell),
  GuideFour.table digits p = SlideCore.corner 3 ∧
      GuideFour.test (GuideFour.table digits) p qs = Bool.true ∧ qs.length = k →
    GuideFour.possible (k - 1) (GuideFour.table digits) p = Bool.false → GuideFour.Exact (GuideFour.table digits) p k
~~~

### GuideFour.first

~~~lean
GuideFour.first : GuideFour.Exact (GuideFour.table 152746380) (2, 2) 12
~~~

### GuideFour.four

~~~lean
GuideFour.four : ∀ (A : SlideCore.Board),
  GuideFour.Completion A ↔
    A = GuideFour.table 152746380 ∨
      A = GuideFour.table 362148750 ∨ A = GuideFour.table 352146780 ∨ A = GuideFour.table 162748350
~~~

### GuideFour.last

~~~lean
GuideFour.last : GuideFour.Exact (GuideFour.table 162748350) (2, 2) 14
~~~

### GuideFour.mixed

~~~lean
GuideFour.mixed : GuideFour.Exact (GuideFour.table 352146780) (2, 2) 12
~~~

### GuideFour.necessary

~~~lean
@GuideFour.necessary : ∀ {A : SlideCore.Board} {p : SlideCore.Cell} {r : Nat},
  SlideCore.Run 3 A id p (SlideCore.corner 3) r → GuideFour.possible r A p = Bool.true
~~~

### GuideFour.play

~~~lean
@GuideFour.play : ∀ {A : SlideCore.Board} {p : SlideCore.Cell} {qs : List SlideCore.Cell},
  GuideFour.off A → GuideFour.test A p qs = Bool.true → SlideCore.Run 3 A id p (SlideCore.corner 3) qs.length
~~~

### GuideFour.second

~~~lean
GuideFour.second : GuideFour.Exact (GuideFour.table 362148750) (2, 2) 12
~~~

### GuideFour.worst

~~~lean
GuideFour.worst : ∀ (k : Nat),
  (∀ (A : SlideCore.Board), GuideFour.Completion A → SlideCore.Run 3 A id (2, 2) (SlideCore.corner 3) k) ↔ 14 ≤ k
~~~

## excess

### MDBudget.FromCircuit.one_query

~~~lean
@MDBudget.FromCircuit.one_query : ∀ {I : Type} {q : Nat} [inst : DecidableEq I] (C : MDFlow.Boolean.Circuit I q),
  C.Ordered →
    (MDBudget.FromCircuit.compile (MDBudget.FromCircuit.encode C)).val = MDBudget.FromTriple.encode C.triple ∧
      (MDBudget.FromCircuit.compile (MDBudget.FromCircuit.encode C)).time +
              (MDBudget.FromTriple.build (MDBudget.FromCircuit.compile (MDBudget.FromCircuit.encode C)).val).time +
            1 ≤
          MDBudget.FromCircuit.prepareCost C.inputs.seq.length q ∧
        MDCalls.BIS.side (MDFlow.Bip.Source.graph C.triple) = MDFlow.Bip.Source.order C.triple ∧
          MDCalls.BIS.Shortest (MDFlow.Bip.Source.graph C.triple)
              (MDCalls.BIS.directions (MDFlow.Bip.Source.graph C.triple) MDFlow.Bip.empty) ∧
            MDFlow.Bip.Card (MDCalls.BIS.Shortest (MDFlow.Bip.Source.graph C.triple))
                (MDBudget.Binary.value (MDBudget.Answer.tape C.triple)) ∧
              (MDBudget.Answer.tape C.triple).length =
                  MDBudget.FromTriple.vertices (C.inputs.seq.length + q) (3 * q + 1) ∧
                MDBudget.Binary.value
                      (MDBudget.FromCircuit.finish (MDBudget.FromCircuit.encode C)
                          (MDBudget.Answer.tape C.triple)).val =
                    C.number ∧
                  (MDBudget.FromCircuit.finish (MDBudget.FromCircuit.encode C) (MDBudget.Answer.tape C.triple)).time ≤
                      MDBudget.FromCircuit.finishCost C.inputs.seq.length q ∧
                    (MDBudget.FromCircuit.finish (MDBudget.FromCircuit.encode C)
                            (MDBudget.Answer.tape C.triple)).val.length ≤
                      2 * (C.inputs.seq.length + q) + 1
~~~

### MDBudget.FromCircuit.table_eval

~~~lean
@MDBudget.FromCircuit.table_eval : ∀ {I : Type} {q : Nat} [inst : DecidableEq I] (D : MDFlow.Boolean.Circuit I q)
  (x : I → Bool),
  D.Ordered →
    let a := MDBudget.FromCircuit.evaluate (MDBudget.FromCircuit.encode D) (List.map (fun i => (i, x i)) D.inputs.seq);
    a.val = List.map (fun i => (i, D.eval x i)) D.triple.atoms.seq ∧
      a.time ≤ MDBudget.FromCircuit.evalCost D.inputs.seq.length q
~~~

### MDBudget.Named.costed

~~~lean
MDBudget.Named.costed : ∀ (s : MDBudget.Named.Form) (b : Bool) (p : MDBudget.PriorityBoard.Puzzle),
  (MDBudget.Named.issue s b).val = Option.some p →
    (MDBudget.Named.issue s b).time ≤ MDBudget.Named.charge p.n ∧
      (∀ (x : MDBudget.Named.Name s → Bool),
          MDBudget.Named.Satisfies s x →
            let z := MDBudget.Named.send s b (MDBudget.Named.answer s x);
            z.time ≤ MDBudget.Named.sendCost p.n ∧
              ∃ v,
                z.val = Option.some v ∧
                  (MDBudget.Named.witness b p v).val = Bool.true ∧
                    (MDBudget.Named.receive p.n s.names b v).val = Option.some (MDBudget.Named.answer s x)) ∧
        ∀ (v : List (Bool × Bool)),
          (MDBudget.Named.witness b p v).val = Bool.true →
            let z := MDBudget.Named.receive p.n s.names b v;
            z.time = 4 * v.length + 5 * s.names.length + 15 ∧
              ∃ x,
                MDBudget.Named.Satisfies s x ∧
                  z.val = Option.some (MDBudget.Named.answer s x) ∧
                    (MDBudget.Named.send s b (MDBudget.Named.answer s x)).val = Option.some v
~~~

### MDBudget.Named.explicit

~~~lean
MDBudget.Named.explicit : ∀ (s : MDBudget.Named.Form) (b : Bool) (p : MDBudget.PriorityBoard.Puzzle),
  (MDBudget.Named.issue s b).val = Option.some p →
    ∃ u,
      (∀ (x : MDBudget.Named.Name s → Bool),
          MDBudget.Named.Satisfies s x →
            (MDBudget.Named.witness b p
                  (MDBudget.Named.binary (MDBudget.Named.word (MDBudget.Named.source s u) b x))).val =
              Bool.true) ∧
        ∀ (v : List (Bool × Bool)),
          (MDBudget.Named.witness b p v).val = Bool.true →
            ∃ x,
              MDBudget.Named.Satisfies s x ∧
                MDBudget.Named.binary (MDBudget.Named.word (MDBudget.Named.source s u) b x) = v ∧
                  (MDBudget.FromShort.readBits p.n s.names b (List.map MDBudget.Test.symbol v)).val =
                    Option.some (MDBudget.Named.answer s x)
~~~

### MDBudget.Named.known_statement

~~~lean
MDBudget.Named.known_statement : ∀ (s : MDBudget.Named.Form) (p : MDBudget.PriorityBoard.Puzzle),
  (MDBudget.Named.issue s Bool.true).val = Option.some p →
    ∃ X,
      MDBudget.Named.Physical p X 0 ∧
        MDBudget.Named.Optimal p X (Geo.score p.n X) ∧
          ((∃ ds,
              MDJoin.Arrow.Moves p.n X ds (Belt.Reversed.rowGoal p.n) ∧
                MDBudget.Named.Optimal p X ds.length ∧ ds ≠ p.steps) ↔
            ∃ x, MDBudget.Named.Satisfies s x)
~~~

### MDBudget.Named.ordinary_statement

~~~lean
MDBudget.Named.ordinary_statement : ∀ (s : MDBudget.Named.Form) (p : MDBudget.PriorityBoard.Puzzle),
  (MDBudget.Named.issue s Bool.false).val = Option.some p →
    ∃ X,
      MDBudget.Named.Physical p X 2 ∧
        (MDBudget.Named.Optimal p X (Geo.score p.n X) ↔ ∃ x, MDBudget.Named.Satisfies s x) ∧
          (MDBudget.Named.Optimal p X (Geo.score p.n X + 2) ↔ ¬∃ x, MDBudget.Named.Satisfies s x)
~~~

### MDBudget.Named.outcome

~~~lean
MDBudget.Named.outcome : ∀ (s : MDBudget.Named.Form) (b : Bool) (h : MDBudget.Named.Well s),
  ∃ p,
    (MDBudget.Named.issue s b).val = Option.some p ∧
      p.n = MDBudget.FromShort.span b s.names.length (List.length s.rows) ∧
        p.cells.size = p.n * p.n ∧
          (MDBudget.Named.issue s b).time ≤ MDBudget.Named.charge p.n ∧
            (MDBudget.Named.verify b p).val = Bool.true ∧
              MDFlow.Bip.Card (fun v => (MDBudget.Named.witness b p v).val = Bool.true) (MDBudget.Named.number s h)
~~~

### MDBudget.Named.total

~~~lean
MDBudget.Named.total : ∀ (s : MDBudget.Named.Form) (b : Bool),
  ((MDBudget.Named.issue s b).val = Option.none ↔ ¬MDBudget.Named.Well s) ∧
    ∀ (h : MDBudget.Named.Well s),
      ∃ p,
        (MDBudget.Named.issue s b).val = Option.some p ∧
          (MDBudget.Named.verify b p).val = Bool.true ∧
            MDFlow.Bip.Card (fun v => (MDBudget.Named.witness b p v).val = Bool.true) (MDBudget.Named.number s h)
~~~

### MDBudget.Priority.certified

~~~lean
@MDBudget.Priority.certified : ∀ {I J : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J] (F : MDFlow.Triple I J)
  (x : I → Bool),
  let b := MDBudget.Priority.bundle (MDBudget.FromTriple.encode F) (Option.some (MDBudget.Priority.input F x));
  MDBudget.Source.Ready (MDFlow.Priority.net F.schema) (MDFlow.Parsimonious.play F x) b.val.fst ∧
    b.val.snd = List.map (fun t => (t, MDFlow.Parsimonious.encode F x t)) (MDFlow.Priority.net F.schema).taps.seq ∧
      b.time ≤ MDBudget.Priority.cap (MDFlow.Bip.Source.n F) (MDFlow.Bip.Source.m F)
~~~

### MDBudget.Priority.taken

~~~lean
@MDBudget.Priority.taken : ∀ {I J : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J] (F : MDFlow.Triple I J),
  let b := MDBudget.Priority.bundle (MDBudget.FromTriple.encode F) Option.none;
  MDBudget.Source.Ready (MDFlow.Priority.net F.schema) (MDFlow.Parsimonious.rescue F) b.val.fst ∧
    b.val.snd = List.map (fun t => (t, MDFlow.Parsimonious.safety F t)) (MDFlow.Priority.net F.schema).taps.seq ∧
      b.time ≤ MDBudget.Priority.cap (MDFlow.Bip.Source.n F) (MDFlow.Bip.Source.m F)
~~~

### MDBudget.PriorityBoard.bonus_count

~~~lean
@MDBudget.PriorityBoard.bonus_count : ∀ {I J : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J]
  (F : MDFlow.Triple I J),
  let N := MDBudget.PriorityBoard.box (MDBudget.Extra.add F);
  MDBudget.Match.shortest N (MDBudget.PriorityBoard.known F) ∧
    (MDBudget.PriorityBoard.known F).length = MDBudget.Match.M N ∧
      ((∃ ds, MDBudget.Match.shortest N ds ∧ ds ≠ MDBudget.PriorityBoard.known F) ↔ F.Sat) ∧
        ((∀ (ds : List MDJoin.Arrow.Dir), MDBudget.Match.shortest N ds → ds = MDBudget.PriorityBoard.known F) ↔
            ¬F.Sat) ∧
          MDFlow.Bip.Card (MDBudget.Match.shortest N) (MDFlow.Bip.Source.satCount F + 1) ∧
            MDJoin.Arrow.Manhattan (MDBudget.Match.side N) (MDBudget.Match.start N) = MDFlow.Bip.Source.satCount F + 1
~~~

### MDBudget.PriorityBoard.bonus_inverse

~~~lean
@MDBudget.PriorityBoard.bonus_inverse : ∀ {I J : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J]
  (F : MDFlow.Triple I J),
  let N := MDBudget.PriorityBoard.box (MDBudget.Extra.add F);
  (∀ (x : I → Bool),
      MDFlow.Bip.Source.Satisfies F x →
        (MDBudget.Match.shortest N (MDBudget.PriorityBoard.more F x) ∧
            MDBudget.PriorityBoard.more F x ≠ MDBudget.PriorityBoard.known F) ∧
          MDBudget.PriorityBoard.original F (MDBudget.PriorityBoard.more F x) = Option.some x) ∧
    ∀ (ds : List MDJoin.Arrow.Dir),
      MDBudget.Match.shortest N ds →
        ds ≠ MDBudget.PriorityBoard.known F →
          ∃ x,
            MDFlow.Bip.Source.Satisfies F x ∧
              MDBudget.PriorityBoard.original F ds = Option.some x ∧ MDBudget.PriorityBoard.more F x = ds
~~~

### MDBudget.PriorityBoard.gap

~~~lean
@MDBudget.PriorityBoard.gap : ∀ {I J : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J] (F : MDFlow.Triple I J),
  let N := MDBudget.PriorityBoard.box F;
  MDJoin.Arrow.Moves (MDBudget.Match.side N) (MDBudget.Match.start N) (MDBudget.PriorityBoard.spare F)
      (Belt.Reversed.rowGoal (MDBudget.Match.side N)) ∧
    (MDBudget.PriorityBoard.spare F).length = MDBudget.Match.M N + 2 ∧
      (MDBudget.Match.ground N ↔ F.Sat) ∧
        (MDBudget.Match.shortest N (MDBudget.PriorityBoard.spare F) ↔ ¬F.Sat) ∧
          (OptimalSearch.Exact (Parking.RealEdge (MDBudget.Match.side N)) (MDBudget.Match.start N)
              (Belt.Reversed.rowGoal (MDBudget.Match.side N)) (MDBudget.Match.M N + 2) ↔
            ¬F.Sat)
~~~

### MDBudget.PriorityBoard.grid_count

Also in / 其他分组　mdarray

~~~lean
@MDBudget.PriorityBoard.grid_count : ∀ {I : Type} [inst : DecidableEq I] {q : Nat} (D : MDFlow.Boolean.Circuit I q),
  D.Ordered →
    let y := MDBudget.PriorityBoard.present Bool.false (MDBudget.FromCircuit.encode D) ⋯;
    let p := y.val;
    p.n = MDBudget.PriorityBoard.scaleSide Bool.false D.inputs.seq.length q ∧
      p.cells.size = p.n * p.n ∧
        y.time ≤ MDBudget.PriorityBoard.charge Bool.false D.inputs.seq.length q ∧
          (MDBudget.Raster.check p.n p.cells (Option.some p.steps.length) p.steps).val = Bool.true ∧
            MDFlow.Bip.Card (fun v => (MDBudget.Raster.accept p.n p.cells Option.none v).val = Bool.true) D.number
~~~

### MDBudget.PriorityBoard.grid_other

Also in / 其他分组　mdarray

~~~lean
@MDBudget.PriorityBoard.grid_other : ∀ {I : Type} [inst : DecidableEq I] {q : Nat} (D : MDFlow.Boolean.Circuit I q),
  D.Ordered →
    let y := MDBudget.PriorityBoard.present Bool.true (MDBudget.FromCircuit.encode D) ⋯;
    let p := y.val;
    p.n = MDBudget.PriorityBoard.scaleSide Bool.true D.inputs.seq.length q ∧
      p.cells.size = p.n * p.n ∧
        y.time ≤ MDBudget.PriorityBoard.charge Bool.true D.inputs.seq.length q ∧
          (MDBudget.Raster.check p.n p.cells Option.none p.steps).val = Bool.true ∧
            MDFlow.Bip.Card (fun v => (MDBudget.Raster.other p.n p.cells p.steps v).val = Bool.true) D.number ∧
              ((∃ v, (MDBudget.Raster.other p.n p.cells p.steps v).val = Bool.true) ↔ ∃ x, D.accepts x = Bool.true)
~~~

### MDBudget.PriorityBoard.one_to_one

~~~lean
@MDBudget.PriorityBoard.one_to_one : ∀ {I J : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J]
  (F : MDFlow.Triple I J),
  (∀ (x : I → Bool),
      MDFlow.Bip.Source.Satisfies F x →
        MDBudget.Match.strict (MDBudget.PriorityBoard.box F) (MDBudget.PriorityBoard.emit F x) ∧
          MDBudget.PriorityBoard.restore F (MDBudget.PriorityBoard.emit F x) = x) ∧
    ∀ (ds : List MDJoin.Arrow.Dir),
      MDBudget.Match.strict (MDBudget.PriorityBoard.box F) ds →
        MDFlow.Bip.Source.Satisfies F (MDBudget.PriorityBoard.restore F ds) ∧
          MDBudget.PriorityBoard.emit F (MDBudget.PriorityBoard.restore F ds) = ds
~~~

### MDBudget.PriorityBoard.total

~~~lean
@MDBudget.PriorityBoard.total : ∀ {I J : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J] (F : MDFlow.Triple I J),
  let N := MDBudget.PriorityBoard.box F;
  MDFlow.Bip.Card (MDBudget.Match.strict N) (MDFlow.Bip.Source.satCount F) ∧
    MDJoin.Arrow.Manhattan (MDBudget.Match.side N) (MDBudget.Match.start N) = MDFlow.Bip.Source.satCount F ∧
      MDFlow.Bip.Card
        (fun v =>
          (MDBudget.Raster.guess (MDBudget.Match.side N)
                (MDBudget.Output.entries (MDBudget.Match.side N) (MDBudget.Match.start N)) v).val =
            Bool.true)
        (MDFlow.Bip.Source.satCount F)
~~~

### MDFlow.Bip.Source.one_query

Also in / 其他分组　mdcount

~~~lean
@MDFlow.Bip.Source.one_query : ∀ {I J : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J] (F : MDFlow.Triple I J),
  MDCalls.BIS.side (MDFlow.Bip.Source.graph F) = MDFlow.Bip.Source.order F ∧
    MDCalls.BIS.Shortest (MDFlow.Bip.Source.graph F)
        (MDCalls.BIS.directions (MDFlow.Bip.Source.graph F) MDFlow.Bip.empty) ∧
      MDFlow.Bip.Card (MDCalls.BIS.Shortest (MDFlow.Bip.Source.graph F)) (MDFlow.Bip.Source.oracle F) ∧
        MDFlow.Bip.Source.satCount F =
          MDFlow.Bip.Source.oracle F / 2 ^ ((2 * MDFlow.Bip.Source.n F + 1) * MDFlow.Bip.Source.n F) %
            2 ^ (2 * MDFlow.Bip.Source.n F + 1)
~~~

### MDFlow.Input.Allowance.threshold

Also in / 其他分组　stair

~~~lean
@MDFlow.Input.Allowance.threshold : ∀ {cs : MDFlow.Input.Raw} (f : Nat → Nat),
  MDFlow.Input.Three cs →
    let c := f (MDFlow.Input.Sharp.budget cs);
    let t := c / 2;
    let N := MDFlow.Input.Sharp.side cs + t;
    let B := MDPad.pad t (MDFlow.Input.Sharp.start cs);
    let K := Geo.score N B + 2 * t;
    OptimalSearch.Sliding.Hard.Filled N B ∧
      B.snd = MDPad.corner N ∧
        (∀ (i : Belt.Reversed.Number N), Geo.weight (Belt.Reversed.rowGoal N) B i ≤ 2) ∧
          Geo.score N B = MDFlow.Input.Sharp.budget cs ∧
            OptimalSearch.Walk (Parking.RealEdge N) B (K + 2) (Belt.Reversed.rowGoal N) ∧
              (OptimalSearch.Exact (Parking.RealEdge N) B (Belt.Reversed.rowGoal N) K ↔ MDFlow.Input.Sat cs) ∧
                (OptimalSearch.Exact (Parking.RealEdge N) B (Belt.Reversed.rowGoal N) (K + 2) ↔ ¬MDFlow.Input.Sat cs) ∧
                  (MDPad.Within B (f (Geo.score N B)) ↔ MDFlow.Input.Sat cs)
~~~

### MDFlow.Input.Batch.Expansion.solved

Also in / 其他分组　stair

~~~lean
@MDFlow.Input.Batch.Expansion.solved : ∀ {k : Nat} {B : MDFlow.Input.Batch k} (E : B.Expansion),
  E.optimal (E.sum + 2 * (E.t + B.errors))
~~~

### MDFlow.Input.Batch.padded_exact

~~~lean
@MDFlow.Input.Batch.padded_exact : ∀ {k : Nat} (B : MDFlow.Input.Batch k) (t : Nat),
  B.frameOptimal t (B.M + 2 * t + 2 * B.errors)
~~~

### MDFlow.Input.Batch.padded_supply

~~~lean
@MDFlow.Input.Batch.padded_supply : ∀ {k : Nat} (B : MDFlow.Input.Batch k) (t : Nat),
  MDStair.Track (B.framed t) (MDPad.framed B.side t B.supplied) (Belt.Reversed.rowGoal (B.side + t)) ∧
    (MDPad.framed B.side t B.supplied).length = B.M + 2 * t + 2 * k
~~~

### MDFlow.Input.Fraction.compare

Also in / 其他分组　stair

~~~lean
@MDFlow.Input.Fraction.compare : ∀ {cs : MDFlow.Input.Raw} {a b : Nat} (h : MDFlow.Input.Three cs),
  0 < b →
    ∀ (u : 16 * a ≤ b),
      let N := MDFlow.Input.Area.newSide cs;
      let c := MDFlow.Input.Fraction.quota cs a b;
      let B := MDFlow.Input.Area.board cs N c ⋯ ⋯;
      let w := MDFlow.Input.Area.supplied cs N c ⋯ ⋯;
      MDFlow.Input.Area.Answer cs N (a * Geo.score N B / b) B w
~~~

### MDFlow.Input.Pair.absolute

Also in / 其他分组　stair

~~~lean
@MDFlow.Input.Pair.absolute : ∀ {f g : MDFlow.Input.Raw} (u : MDFlow.Input.Three f) (v : MDFlow.Input.Three g)
  (E : (MDFlow.Input.Pair.duo u v).Expansion),
  E.optimal (E.sum + 2 * (E.t + 1)) ↔ MDFlow.Input.Sat f ∧ ¬MDFlow.Input.Sat g
~~~

### MDFlow.Input.Pair.function_mass

~~~lean
@MDFlow.Input.Pair.function_mass : ∀ {f g : MDFlow.Input.Raw} (u : MDFlow.Input.Three f) (v : MDFlow.Input.Three g)
  (h : Nat → Nat),
  1 ≤ h (MDFlow.Input.Pair.duo u v).M →
    let B := MDFlow.Input.Pair.duo u v;
    let t := h B.M - 1;
    let M := Geo.score (B.side + t) (B.framed t);
    let w := MDPad.framed B.side t B.supplied;
    (B.frameOptimal t (M + 2 * h M) ↔ MDFlow.Input.Sat f ∧ ¬MDFlow.Input.Sat g) ∧
      MDStair.Track (B.framed t) w (Belt.Reversed.rowGoal (B.side + t)) ∧ w.length = M + 2 * h M + 2
~~~

### MDFlow.Input.Pair.function_side

~~~lean
@MDFlow.Input.Pair.function_side : ∀ {f g : MDFlow.Input.Raw} (u : MDFlow.Input.Three f) (v : MDFlow.Input.Three g)
  (N : Nat) (s : 4 * (MDFlow.Input.Pair.duo u v).side ≤ N) (h : Nat → Nat),
  1 ≤ h N →
    ∀ (upper : 256 * (h N - 1) ≤ N * N),
      let E := MDFlow.Input.Pair.enlarged u v N (h N - 1) s upper;
      (E.optimal (E.sum + 2 * h E.N) ↔ MDFlow.Input.Sat f ∧ ¬MDFlow.Input.Sat g) ∧
        MDStair.Track E.board E.word (Belt.Reversed.rowGoal E.N) ∧ E.word.length = E.sum + 2 * h E.N + 2
~~~

### MDFlow.Input.Pair.percentage

~~~lean
@MDFlow.Input.Pair.percentage : ∀ {f g : MDFlow.Input.Raw} (u : MDFlow.Input.Three f) (v : MDFlow.Input.Three g)
  (a b : Nat),
  0 < a →
    ∀ (q : 0 < b),
      let B := MDFlow.Input.Pair.copies u v b q;
      let t := MDFlow.Input.Pair.reach u v a b q;
      let M := Geo.score (B.side + t) (B.framed t);
      B.frameOptimal t (M + a * M / b) ↔ MDFlow.Input.Sat f ∧ ¬MDFlow.Input.Sat g
~~~

### MDFlow.Input.Pair.presented

~~~lean
@MDFlow.Input.Pair.presented : ∀ {f g : MDFlow.Input.Raw} (u : MDFlow.Input.Three f) (v : MDFlow.Input.Three g)
  (a b : Nat),
  0 < a →
    ∀ (q : 0 < b),
      let B := MDFlow.Input.Pair.copies u v b q;
      let t := MDFlow.Input.Pair.reach u v a b q;
      let M := Geo.score (B.side + t) (B.framed t);
      let w := MDPad.framed B.side t B.supplied;
      OptimalSearch.Sliding.Hard.Filled (B.side + t) (B.framed t) ∧
        (B.framed t).snd = MDPad.corner (B.side + t) ∧
          (∀ (i : Belt.Reversed.Number (B.side + t)),
              Geo.weight (Belt.Reversed.rowGoal (B.side + t)) (B.framed t) i ≤ 2) ∧
            MDStair.Track (B.framed t) w (Belt.Reversed.rowGoal (B.side + t)) ∧ w.length = M + a * M / b + 2 * b
~~~

### MDFlow.Input.Pair.quadratic

Also in / 其他分组　stair

~~~lean
@MDFlow.Input.Pair.quadratic : ∀ {f g : MDFlow.Input.Raw} (u : MDFlow.Input.Three f) (v : MDFlow.Input.Three g)
  (a b : Nat) (p : 0 < a) (h : 128 * a ≤ b),
  let E := MDFlow.Input.Pair.quad u v a b p h;
  E.optimal (E.sum + MDFlow.Input.Area.quota a b E.N) ↔ MDFlow.Input.Sat f ∧ ¬MDFlow.Input.Sat g
~~~

### MDFlow.Input.Pair.relative

~~~lean
@MDFlow.Input.Pair.relative : ∀ {f g : MDFlow.Input.Raw} (u : MDFlow.Input.Three f) (v : MDFlow.Input.Three g)
  (a b : Nat) (pa : 0 < a) (h : 16 * a ≤ b),
  let E := MDFlow.Input.Pair.compact u v a b pa h;
  E.optimal (E.sum + a * E.sum / b) ↔ MDFlow.Input.Sat f ∧ ¬MDFlow.Input.Sat g
~~~

### MDFlow.Input.Sharp.classification

Also in / 其他分组　manhattan

~~~lean
MDFlow.Input.Sharp.classification : ∀ (cs : MDFlow.Input.Raw),
  MDFlow.Input.Three cs →
    MDFlow.Input.Sharp.side cs ≤ 3672 * List.length cs + 1755 ∧
      OptimalSearch.Sliding.Hard.Filled (MDFlow.Input.Sharp.side cs) (MDFlow.Input.Sharp.start cs) ∧
        (MDFlow.Input.Sharp.start cs).snd = (↑(MDFlow.Input.Sharp.side cs), ↑(MDFlow.Input.Sharp.side cs)) ∧
          0 < MDFlow.Input.Sharp.budget cs ∧
            (∀ (i : Belt.Reversed.Number (MDFlow.Input.Sharp.side cs)),
                Geo.weight (Belt.Reversed.rowGoal (MDFlow.Input.Sharp.side cs)) (MDFlow.Input.Sharp.start cs) i ≤ 2) ∧
              (28 * MDFlow.Input.Sharp.budget cs ≤ MDFlow.Input.Sharp.side cs * MDFlow.Input.Sharp.side cs ∧
                  MDFlow.Input.Sharp.side cs * MDFlow.Input.Sharp.side cs ≤ 56 * MDFlow.Input.Sharp.budget cs) ∧
                MDFlow.Input.Sharp.solves cs (MDFlow.Input.Sharp.supplied cs) ∧
                  List.length (MDFlow.Input.Sharp.supplied cs) = MDFlow.Input.Sharp.budget cs + 2 ∧
                    (MDFlow.Input.Sharp.feasible cs (MDFlow.Input.Sharp.budget cs) ↔ MDFlow.Input.Sat cs) ∧
                      (MDFlow.Input.Sharp.optimal cs (MDFlow.Input.Sharp.budget cs) ↔ MDFlow.Input.Sat cs) ∧
                        (MDFlow.Input.Sharp.optimal cs (List.length (MDFlow.Input.Sharp.supplied cs)) ↔
                          ¬MDFlow.Input.Sat cs)
~~~

### MDFlow.Input.Sharp.constant

Also in / 其他分组　manhattan

~~~lean
MDFlow.Input.Sharp.constant : ∀ (cs : MDFlow.Input.Raw) (c : Nat),
  MDFlow.Input.Three cs → (MDPad.Within (MDPad.pad (c / 2) (MDFlow.Input.Sharp.start cs)) c ↔ MDFlow.Input.Sat cs)
~~~

### MDFlow.Input.Sharp.read_ok

Also in / 其他分组　manhattan

~~~lean
MDFlow.Input.Sharp.read_ok : ∀ (cs : MDFlow.Input.Raw) (u : MDVisit.Word),
  MDFlow.Input.Sharp.solves cs u →
    List.length u = MDFlow.Input.Sharp.budget cs → MDFlow.Input.Holds cs (MDFlow.Input.Sharp.read cs u)
~~~

### MDFlow.Input.Sharp.slope

Also in / 其他分组　manhattan

~~~lean
MDFlow.Input.Sharp.slope : ∀ (cs : MDFlow.Input.Raw) {a b : Nat},
  a < 2 * b →
    MDFlow.Input.Three cs →
      let t := MDPad.width a b (MDFlow.Input.Sharp.side cs);
      MDPad.Within (MDPad.pad t (MDFlow.Input.Sharp.start cs)) (a * (MDFlow.Input.Sharp.side cs + t) / b) ↔
        MDFlow.Input.Sat cs
~~~

### MDFlow.Input.Sharp.supplied_ok

~~~lean
MDFlow.Input.Sharp.supplied_ok : ∀ (cs : MDFlow.Input.Raw),
  MDFlow.Input.Sharp.solves cs (MDFlow.Input.Sharp.supplied cs) ∧
    List.length (MDFlow.Input.Sharp.supplied cs) = MDFlow.Input.Sharp.budget cs + 2
~~~

### MDFlow.Input.Sharp.write_ok

Also in / 其他分组　manhattan

~~~lean
MDFlow.Input.Sharp.write_ok : ∀ (cs : MDFlow.Input.Raw),
  MDFlow.Input.Three cs →
    ∀ {v : Int → Bool},
      MDFlow.Input.Holds cs v →
        MDFlow.Input.Sharp.solves cs (MDFlow.Input.Sharp.write cs v) ∧
          List.length (MDFlow.Input.Sharp.write cs v) = MDFlow.Input.Sharp.budget cs ∧
            ∀ (x : Int), x ∈ MDFlow.Input.names cs → MDFlow.Input.Sharp.read cs (MDFlow.Input.Sharp.write cs v) x = v x
~~~

### MDFlow.Input.Tune.amount

~~~lean
@MDFlow.Input.Tune.amount : ∀ {f g : MDFlow.Input.Raw} (hf : MDFlow.Input.Three f) (hg : MDFlow.Input.Three g)
  (q r : Nat), 0 < q → r ≤ 2 → (MDFlow.Input.Tune.line hf hg q r).M = 2 * (q * MDFlow.Input.Tune.blocks f g q r + r)
~~~

### MDFlow.Input.Tune.compact_size

~~~lean
@MDFlow.Input.Tune.compact_size : ∀ {f g : MDFlow.Input.Raw} (hf : MDFlow.Input.Three f) (hg : MDFlow.Input.Three g)
  (a b : Nat) (p : 0 < a) (small : 16 * a ≤ b),
  (MDFlow.Input.Tune.compact hf hg a b p small).n = 140 * ((b - 2 * a) * MDFlow.Input.Tune.size f g (b - 2 * a)) - 3
~~~

### MDFlow.Input.Tune.percentage

~~~lean
@MDFlow.Input.Tune.percentage : ∀ {f g : MDFlow.Input.Raw} (hf : MDFlow.Input.Three f) (hg : MDFlow.Input.Three g)
  (a b : Nat), 0 < a → 0 < b → MDFlow.Input.Tune.test f g (MDFlow.Input.Tune.wide hf hg a b) a b
~~~

### MDFlow.Input.Tune.relative

~~~lean
@MDFlow.Input.Tune.relative : ∀ {f g : MDFlow.Input.Raw} (hf : MDFlow.Input.Three f) (hg : MDFlow.Input.Three g)
  (a b : Nat) (p : 0 < a) (small : 16 * a ≤ b),
  MDFlow.Input.Tune.test f g (MDFlow.Input.Tune.compact hf hg a b p small) a b
~~~

### MDFlow.Input.Tune.wide_size

~~~lean
@MDFlow.Input.Tune.wide_size : ∀ {f g : MDFlow.Input.Raw} (hf : MDFlow.Input.Three f) (hg : MDFlow.Input.Three g)
  (a b : Nat),
  0 < b →
    let n := MDFlow.Input.Tune.size f g b;
    (MDFlow.Input.Tune.wide hf hg a b).n ≤ n + a * (n * n)
~~~

### MDFlow.Parsimonious.Examples.empty_count

~~~lean
MDFlow.Parsimonious.Examples.empty_count : MDFlow.Bip.Card
  (MDBudget.Match.strict (MDFlow.Priority.net MDFlow.Parsimonious.Examples.zero.schema)) 1
~~~

### MDFlow.Parsimonious.Examples.impossible_count

~~~lean
MDFlow.Parsimonious.Examples.impossible_count : MDFlow.Bip.Card
  (MDBudget.Match.strict (MDFlow.Priority.net MDFlow.Parsimonious.Examples.impossible.schema)) 0
~~~

### MDFlow.Parsimonious.backup

~~~lean
@MDFlow.Parsimonious.backup : ∀ {I J : Type} (F : MDFlow.Triple I J) [inst : DecidableEq I] [inst_1 : DecidableEq J],
  MDFlow.Valid (MDFlow.Priority.net F.schema) (MDFlow.Parsimonious.safety F) (MDFlow.Parsimonious.rescue F) ∧
    MDFlow.Parsimonious.safety F (MDFlow.Priority.net F.schema).guard = Bool.true
~~~

### MDFlow.Parsimonious.backward

~~~lean
@MDFlow.Parsimonious.backward : ∀ {I J : Type} (F : MDFlow.Triple I J) [inst : DecidableEq I] [inst_1 : DecidableEq J]
  {ρ : MDFlow.Control I J → Bool}
  {ys : List (MDFlow.Port (MDFlow.Control I J) (MDFlow.Priority.Tests (MDFlow.Test I J)))},
  MDFlow.Valid (MDFlow.Priority.net F.schema) ρ ys →
    ρ (MDFlow.Priority.net F.schema).guard = Bool.false →
      MDFlow.Bip.Source.Satisfies F (MDFlow.Parsimonious.decode F ρ) ∧
        MDFlow.Parsimonious.encode F (MDFlow.Parsimonious.decode F ρ) = ρ
~~~

### MDFlow.Parsimonious.forward

~~~lean
@MDFlow.Parsimonious.forward : ∀ {I J : Type} (F : MDFlow.Triple I J) [inst : DecidableEq I] [inst_1 : DecidableEq J]
  {x : I → Bool},
  MDFlow.Bip.Source.Satisfies F x →
    MDFlow.Valid (MDFlow.Priority.net F.schema) (MDFlow.Parsimonious.encode F x) (MDFlow.Parsimonious.play F x) ∧
      MDFlow.Parsimonious.encode F x (MDFlow.Priority.net F.schema).guard = Bool.false ∧
        MDFlow.Parsimonious.decode F (MDFlow.Parsimonious.encode F x) = x
~~~

### MDFlow.Parsimonious.law

~~~lean
@MDFlow.Parsimonious.law : ∀ {I J : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J] (F : MDFlow.Triple I J),
  MDBudget.Match.Law (MDFlow.Priority.net F.schema) (MDFlow.Bip.Source.Satisfies F) (MDFlow.Parsimonious.encode F)
    (MDFlow.Parsimonious.decode F) (MDFlow.Parsimonious.play F)
~~~

### MDFlow.Parsimonious.sizes

~~~lean
@MDFlow.Parsimonious.sizes : ∀ {I J : Type} (F : MDFlow.Triple I J) [inst : DecidableEq I] [inst_1 : DecidableEq J],
  (MDFlow.Priority.net F.schema).taps.seq.length = 6 * F.atoms.seq.length + 2 * F.clauses.seq.length + 1 ∧
    (MDFlow.Priority.net F.schema).clocks.seq.length = 5 * (F.clauses.seq.length + 2 * F.atoms.seq.length)
~~~

### MDFlow.Short.CNF.parsimonious

~~~lean
@MDFlow.Short.CNF.parsimonious : ∀ {I J : Type} (F : MDFlow.Short.CNF I J) [inst : DecidableEq I],
  F.number = MDFlow.Bip.Source.satCount F.triple
~~~

### MDGrid.Tables.active_output

Also in / 其他分组　mdcount

~~~lean
MDGrid.Tables.active_output : ∀ (cs : MDFlow.Input.Raw),
  let N := MDFlow.Input.net cs;
  let n := (MDGrid.layout N).n;
  28 * MDGrid.Tables.volume N ≤ n * n ∧ n * n ≤ 64 * MDGrid.Tables.volume N
~~~

### MDPad.tiny

Also in / 其他分组　manhattan

~~~lean
@MDPad.tiny : ∀ {n : Nat} {X : Belt.Reversed.Normal n},
  X.snd = MDPad.corner n →
    (∀ (i : Belt.Reversed.Number n), Geo.weight (Belt.Reversed.rowGoal n) X i ≤ 1) →
      (OptimalSearch.Walk (Parking.RealEdge n) X (Geo.score n X) (Belt.Reversed.rowGoal n) ↔
        X = Belt.Reversed.rowGoal n)
~~~

### MDStair.Strip.supplied

~~~lean
MDStair.Strip.supplied : ∀ (u : Nat),
  MDStair.Track (MDStair.Strip.board u) (MDStair.Strip.word u) (Belt.Reversed.rowGoal (u + 2))
~~~

### MDStair.combined

Also in / 其他分组　stair

~~~lean
@MDStair.combined : ∀ {k : Nat} {bad : Fin k → Bool} (n : Fin k → Nat) (D : Nat) (pos : 1 ≤ k)
  (sides : ∀ (i : Fin k), 0 < n i) (wide : ∀ (i : Fin k), n i + 4 * k + 8 ≤ D) {X : MDStair.Puzzles n},
  MDStair.Legal X →
    MDStair.Ring.Solves X bad →
      MDStair.Ring.Stops X bad →
        (MDStair.Ring.Solves X fun x => Bool.true) →
          MDStair.Result X bad ((MDStair.make n D pos sides wide).board X) (4 * (k * D))
~~~

## five

### Five.witness

~~~lean
Five.witness : Physical.Walk Five.corner Five.src Five.corner Five.short id Five.corner ∧
  Five.short.length = 14 ∧
    (∀ (us : List (Physical.Pos 5)),
        Physical.Walk Five.corner Five.src Five.corner us id Five.corner → Five.short.length ≤ us.length) ∧
      Physical.Walk Five.corner Five.src Five.corner Five.long id Five.corner ∧ Five.long.length = 16 ∧ Five.Proper
~~~

## fivecounts

### Geo.Tiny.Sample.exact_counts

~~~lean
Geo.Tiny.Sample.exact_counts : (Geo.Tiny.Count 45584 fun x =>
    ∃ g, OptimalSearch.Strict (Parking.RealEdge 5) (Geo.score 5) 1 65 Geo.Tiny.S g x) ∧
  Geo.Tiny.Count 99980 fun w => ∃ y, Geo.Tiny.Below w y
~~~

### Geo.Tiny.Sample.forced

~~~lean
Geo.Tiny.Sample.forced : Geo.Forced 5 45584 1 65 Geo.Tiny.S (Geo.score 5)
~~~

### Geo.Tiny.Sample.summary

~~~lean
Geo.Tiny.Sample.summary : Belt.Solid 5 Geo.Tiny.S ∧
  Geo.Tiny.Follows Geo.Tiny.S Geo.Tiny.answer.toList (Belt.Reversed.rowGoal 5) ∧
    Geo.Tiny.answer.toList.length = 65 ∧
      OptimalSearch.Exact (Parking.RealEdge 5) Geo.Tiny.S (Belt.Reversed.rowGoal 5) 65 ∧
        Geo.score 5 Geo.Tiny.S = 63 ∧
          Geo.Forced 5 45584 1 65 Geo.Tiny.S (Geo.score 5) ∧
            (Geo.Tiny.Count 45584 fun x =>
                ∃ g, OptimalSearch.Strict (Parking.RealEdge 5) (Geo.score 5) 1 65 Geo.Tiny.S g x) ∧
              Geo.Tiny.Count 99980 fun w => ∃ y, Geo.Tiny.Below w y
~~~

## freight

### Freight.all_solved

~~~lean
@Freight.all_solved : ∀ {n m : Nat} {A : SlideCore.Board} {a : SlideCore.Cell},
  SlideCore.Finishing.Best n A a m →
    Freight.md n A a ≤ m ∧ (m - Freight.md n A a) ^ 2 ≤ (Freight.K + 2 ^ 64) ^ 2 * n ^ 5
~~~

### Freight.exact_range

~~~lean
@Freight.exact_range : ∀ {n m : Nat} {A : SlideCore.Board} {a : SlideCore.Cell},
  5 ≤ n → SlideCore.Finishing.Best n A a m → Freight.md n A a ≤ m ∧ (m - Freight.md n A a) ^ 2 ≤ Freight.K ^ 2 * n ^ 5
~~~

### Freight.pointwise

~~~lean
@Freight.pointwise : ∀ {n : Nat} {A : SlideCore.Board} {a : SlideCore.Cell},
  5 ≤ n →
    SlideCore.Solvable n A a →
      ∃ k, Freight.Root n k ∧ SlideCore.Run n A id a (SlideCore.corner n) (Freight.md n A a + Freight.K * (n * n * k))
~~~

### Freight.square_bound

~~~lean
@Freight.square_bound : ∀ {n k : Nat} {A : SlideCore.Board} {a : SlideCore.Cell},
  5 ≤ n →
    Freight.Root n k →
      SlideCore.Solvable n A a →
        SlideCore.Run n A id a (SlideCore.corner n) (Freight.md n A a + Freight.K * (n * n * k))
~~~

### Freight.worst_goal

Also in / 其他分组　square

~~~lean
@Freight.worst_goal : ∀ {n : Nat},
  5 ≤ n →
    ∃ m,
      SlideCore.MaxGoal n m ∧
        (∀ (t : Nat), SlideCore.MaxGoal n t → t = m) ∧ n ^ 3 ≤ m + 3 * n + 2 ∧ (m - n ^ 3) ^ 2 ≤ Freight.K ^ 2 * n ^ 5
~~~

### SharedGrid.delivery

~~~lean
@SharedGrid.delivery : SharedGrid.Delivery 500000
~~~

### SharedGrid.placement

~~~lean
@SharedGrid.placement : SharedGrid.Placement 10000000
~~~

## gap

### Geo.Family.both

~~~lean
@Geo.Family.both : ∀ {n N scale : Nat} {S : Belt.Reversed.Normal n} {r k : Nat},
  Geo.Family n k N r S → 0 < scale → Geo.GapSpectrum n N scale S
~~~

### Geo.Gate.family

~~~lean
@Geo.Gate.family : ∀ {n q k : Nat},
  Geo.Gate n q k → 2 ≤ q → 256 * q ≤ n → 0 < k → ∃ S, Geo.Family n k (Geo.multiplicity q) (Geo.depth q) S
~~~

### Geo.LocalGate.connection

~~~lean
@Geo.LocalGate.connection : ∀ {n q k : Nat} {G : Geo.LocalGate n q k} {f g b c t : Geo.Flow} {via : Geo.XY},
  0 < n →
    Geo.Sound n (Geo.Nest.edge q, 1) (1, 1) f →
      Geo.Sound n (1, 1) (Geo.Nest.edge q, 3) g →
        Geo.Nest.Above (Geo.Nest.edge q) f →
          Geo.Nest.Sealed (Geo.Nest.edge q) t →
            Geo.Nest.Metric t →
              Geo.compose f g = t →
                ∀ {i : Fin k} {l : Belt.Reversed.Number n},
                  (Belt.Reversed.rowGoal n).fst l = G.port i →
                    Geo.Sound n (↑n, ↑n) via b →
                      Geo.Sound n via (Geo.Nest.edge q, 1) c →
                        (b (G.port i)).pos ≠ G.port i →
                          G.Inlet i (Geo.compose b c) →
                            Geo.Route n (G.board (Geo.Nest.edge q, 3) t) (G.board (1, 1) f) ∧
                              Geo.Slip n (G.board (1, 1) f) l
~~~

### Geo.LocalGate.family

~~~lean
@Geo.LocalGate.family : ∀ {n q k : Nat},
  Geo.LocalGate n q k → 2 ≤ q → 256 * q ≤ n → 0 < k → ∃ S, Geo.Family n k (Geo.multiplicity q) (Geo.depth q) S
~~~

### Geo.LocalGate.marked

~~~lean
@Geo.LocalGate.marked : ∀ {n q k : Nat},
  Geo.LocalGate n q k →
    2 ≤ q → 256 * q ≤ n → 0 < k → ∃ S, Geo.Family n k (Geo.multiplicity q) (Geo.depth q) S ∧ Geo.Marked n q S
~~~

### Geo.Serial.no_more

~~~lean
@Geo.Serial.no_more : ∀ {n : Nat},
  2 ≤ n →
    ∀ {w : List (Belt.Reversed.Normal n)},
      OptimalSearch.Distinct w →
        (∀ (x : Belt.Reversed.Normal n), x ∈ w → OptimalSearch.Sliding.Hard.Filled n x) → w.length ≤ 2 ^ Geo.inputBits n
~~~

### Geo.Tiny.result

~~~lean
Geo.Tiny.result : (Geo.Tiny.display.length = 25 ∧
    ∀ (i : Fin 25),
      Geo.Tiny.display.get! ↑i ≤ 24 ∧ Geo.Tiny.atCell Geo.Tiny.S (Geo.Tiny.display.get! ↑i) = Geo.Tiny.xy ↑i) ∧
  Belt.Solid 5 Geo.Tiny.S ∧
    Geo.Tiny.Follows Geo.Tiny.S Geo.Tiny.answer.toList (Belt.Reversed.rowGoal 5) ∧
      Geo.Tiny.answer.toList.length = 65 ∧
        OptimalSearch.Exact (Parking.RealEdge 5) Geo.Tiny.S (Belt.Reversed.rowGoal 5) 65 ∧ Geo.score 5 Geo.Tiny.S = 63
~~~

### Geo.all_priorities

~~~lean
@Geo.all_priorities : ∀ {n : Nat},
  512 ≤ n →
    let q := n / 256;
    let N := Belt.fact q ^ q;
    0 < N ∧
      2 ^ Geo.inputBits n ≤ N ^ 6193152 ∧
        ∃ S,
          Geo.DistantCloud n N (Geo.depth q) S ∧
            (Geo.depth q ≤ Geo.score n S ∧ Geo.score n S ≤ (n * n - 1) * (2 * (n - 1))) ∧
              Geo.AllPolicies n N S ∧ ∀ (L : Nat), 0 < L → Geo.TwinSpectrum n N L S
~~~

### Geo.all_scales

~~~lean
@Geo.all_scales : ∀ {n : Nat},
  512 ≤ n →
    let q := n / 256;
    let N := Belt.fact q ^ q;
    0 < N ∧
      2 ^ Geo.inputBits n ≤ N ^ 6193152 ∧
        ∃ S,
          Geo.DistantCloud n N (Geo.depth q) S ∧
            (Geo.depth q ≤ Geo.score n S ∧ Geo.score n S ≤ (n * n - 1) * (2 * (n - 1))) ∧ Geo.AllPolicies n N S
~~~

### Geo.careful_error

~~~lean
@Geo.careful_error : ∀ {n L d : Nat} {v : Belt.Reversed.Normal n},
  0 < L →
    OptimalSearch.Exact (Parking.RealEdge n) v (Belt.Reversed.rowGoal n) d →
      ∀ (b : Nat),
        L * Geo.score n v ≤ Geo.careful n L b v ∧
          if d ≤ b ∨ Geo.score n v = d then Geo.careful n L b v = L * d else Geo.careful n L b v + 1 = L * d
~~~

### Geo.careful_good

~~~lean
Geo.careful_good : ∀ (n L b : Nat),
  OptimalSearch.Admissible (Parking.RealEdge n) (Geo.careful n L b) L (Belt.Reversed.rowGoal n) ∧
    Geo.Smooth n L (Geo.careful n L b) ∧
      OptimalSearch.AStar.Early.Last (Parking.RealEdge n) (Belt.Reversed.rowGoal n) (Geo.careful n L b) L
~~~

### Geo.closed_bound

~~~lean
@Geo.closed_bound : ∀ {n k : Nat} {s : Belt.Reversed.Normal n} {R : Geo.XY → Prop},
  0 < n →
    ¬R (Belt.Reversed.rowGoal n).snd →
      Geo.Boundary R →
        Geo.ClosedTiles n R s →
          OptimalSearch.Walk (Parking.RealEdge n) s k (Belt.Reversed.rowGoal n) → Geo.score n s + 2 ≤ k
~~~

### Geo.converges

~~~lean
@Geo.converges : ∀ {n : Nat},
  512 ≤ n →
    let q := n / 256;
    let N := Belt.fact q ^ q;
    2 ^ Geo.inputBits n ≤ N ^ 6193152 ∧
      ∃ S,
        let D := Geo.score n S + 2;
        Geo.Family n 1 N (Geo.depth q) S ∧
          Geo.Marked n q S ∧
            (n ^ 3 ≤ 384 ^ 3 * D ∧ D ≤ 2 * n ^ 3) ∧
              StandardMD.Complete S D 1 ∧
                Geo.Forced n N 1 D S (Geo.score n) ∧
                  ∀ (L : Nat),
                    0 < L →
                      Geo.GapSpectrum n N L S ∧
                        ∀ (b : Nat), b ≤ Geo.depth q + 1 → Geo.Forced n N L D S (Geo.careful n L b)
~~~

### Geo.cubic_from

~~~lean
@Geo.cubic_from : ∀ {n : Nat},
  512 ≤ n →
    ∀ {D : Nat}, Geo.depth (n / 256) ≤ D → D ≤ (n * n - 1) * (2 * (n - 1)) + 2 → n ^ 3 ≤ 384 ^ 3 * D ∧ D ≤ 2 * n ^ 3
~~~

### Geo.exact_gap

~~~lean
@Geo.exact_gap : ∀ {n : Nat},
  512 ≤ n →
    let q := n / 256;
    let N := Belt.fact q ^ q;
    ∃ S, Geo.Family n 1 N (Geo.depth q) S ∧ Geo.Forced n N 1 (Geo.score n S + 2) S (Geo.score n)
~~~

### Geo.first_generation

~~~lean
@Geo.first_generation : ∀ {n : Nat},
  512 ≤ n →
    let q := n / 256;
    let N := Geo.multiplicity q;
    let R := q * q * (4 * q + 2);
    2 ^ Geo.inputBits n ≤ N ^ 6193152 ∧
      2 ≤ R ∧
        ∃ S,
          Geo.DistantCloud n N R S ∧
            Geo.Hard n N S ∧
              R ≤ Geo.score n S ∧
                Geo.score n S ≤ (n * n - 1) * (2 * (n - 1)) ∧
                  ∀ (L : Nat), 0 < L → Geo.Generation n N L S ∧ Geo.RadiusCases n N R L S
~~~

### Geo.local_error

~~~lean
@Geo.local_error : ∀ {n : Nat} {S u : Belt.Reversed.Normal n} {g h : Nat},
  OptimalSearch.Walk (Parking.RealEdge n) S g u →
    OptimalSearch.Walk (Parking.RealEdge n) u h (Belt.Reversed.rowGoal n) →
      g + h = Geo.score n S + 2 → Geo.score n u ≤ h ∧ h ≤ Geo.score n u + 2
~~~

### Geo.local_penalty

~~~lean
@Geo.local_penalty : ∀ {n k : Nat} {s : Belt.Reversed.Normal n} {R : Geo.XY → Prop},
  0 < n →
    ¬R (Belt.Reversed.rowGoal n).snd →
      Geo.Outward n R s →
        Geo.ClosedTiles n R s →
          OptimalSearch.Walk (Parking.RealEdge n) s k (Belt.Reversed.rowGoal n) → Geo.score n s + 2 ≤ k
~~~

### Geo.radius_gap

~~~lean
@Geo.radius_gap : ∀ {n : Nat},
  512 ≤ n →
    let q := n / 256;
    let N := Belt.fact q ^ q;
    2 ^ Geo.inputBits n ≤ N ^ 6193152 ∧
      ∃ S,
        Geo.Family n 1 N (Geo.depth q) S ∧
          Geo.Forced n N 1 (Geo.score n S + 2) S (Geo.score n) ∧
            ∀ (L b : Nat), 0 < L → b ≤ Geo.depth q + 1 → Geo.Forced n N L (Geo.score n S + 2) S (Geo.careful n L b)
~~~

### OptimalSearch.AStar.Tie.profile_curve

~~~lean
@OptimalSearch.AStar.Tie.profile_curve : ∀ {X : Type} {E : X → X → Prop} {s t : X} {next : X → List X} {scale D : Nat}
  [inst : DecidableEq X],
  OptimalSearch.Enumerates E next →
    OptimalSearch.AStar.Tie.Returns E s t →
      OptimalSearch.Exact E s t D →
        0 < scale →
          ∃ xs,
            OptimalSearch.AStar.Tie.IntervalList E s t D xs ∧
              let f := OptimalSearch.AStar.Tie.profile next (OptimalSearch.AStar.Tie.exactH E t scale) scale s t D;
              f 0 = D ∧ f xs.length = xs.length ∧ OptimalSearch.AStar.Tie.UnitRises f xs.length
~~~

### OptimalSearch.AStar.Tie.range

~~~lean
@OptimalSearch.AStar.Tie.range : ∀ {X : Type} {E : X → X → Prop} {s t : X} {next : X → List X} {scale D : Nat}
  [inst : DecidableEq X],
  OptimalSearch.Enumerates E next →
    OptimalSearch.AStar.Tie.Returns E s t →
      OptimalSearch.Exact E s t D →
        0 < scale →
          ∃ xs,
            OptimalSearch.AStar.Tie.IntervalList E s t D xs ∧
              ∀ (k : Nat),
                OptimalSearch.AStar.Tie.Counts next (OptimalSearch.AStar.Tie.exactH E t scale) scale s t D k ↔
                  D ≤ k ∧ k ≤ xs.length
~~~

### OptimalSearch.IDAStar.Perfect.direct

~~~lean
@OptimalSearch.IDAStar.Perfect.direct : ∀ {X : Type} {E : X → X → Prop} {s t : X} {next : X → List X} {scale D : Nat}
  [inst : DecidableEq X],
  OptimalSearch.Enumerates E next →
    OptimalSearch.AStar.Tie.Returns E s t →
      OptimalSearch.Exact E s t D →
        0 < scale →
          ∀ (prune : Bool) (fuel : Nat),
            ∃ r,
              OptimalSearch.IDAStar.run next (OptimalSearch.AStar.Tie.exactH E t scale) scale s t prune (fuel + 1) =
                  Option.some r ∧
                r.last = Option.none ∧
                  r.threshold = scale * D ∧
                    r.goal.x = t ∧
                      r.goal.g = D ∧
                        OptimalSearch.IDAStar.Perfect.Route E (OptimalSearch.IDAStar.root s) r.finalLog r.goal ∧
                          r.finalLog.length = D ∧
                            OptimalSearch.cardinal (List.map OptimalSearch.IDAStar.Frame.x r.finalLog) = D
~~~

### StandardMD.all

~~~lean
@StandardMD.all : ∀ {n k : Nat} {S : Belt.Reversed.Normal n},
  OptimalSearch.Walk (Parking.RealEdge n) S k (Belt.Reversed.rowGoal n) →
    let D := OptimalSearch.Relative.distance (Parking.RealEdge n) (Belt.Reversed.rowGoal n) S;
    ∃ r, StandardMD.Complete S D r
~~~

## gateword

### SizeGate.Word.binary_gate

~~~lean
SizeGate.Word.binary_gate : ∀ (d : SizeGate.Word.Kind) (z : SizeGate.Tape),
  let m := List.length z;
  (SizeGate.Gate (SizeGate.threshold (SizeGate.Word.radius d)) SizeGate.Mode.binary z ↔
      SizeGate.Word.Quantified d SizeGate.Mode.binary z (2 ^ (66 + m * 4))) ∧
    ∀ (u v : Threshold.Bits), SizeGate.Word.work d SizeGate.Mode.binary z u v ≤ 2 ^ (69 + m * 5)
~~~

### SizeGate.Word.loops

~~~lean
SizeGate.Word.loops : ∀ (z : SizeGate.Tape),
  SizeGate.Gate (SizeGate.threshold SizeGate.loopover) SizeGate.Mode.unary z ↔
    ∀ (u : Threshold.Bits),
      List.length u ≤ (List.length z + 3) * (2 ^ 11 * List.length z ^ 2) →
        ∃ v,
          List.length v ≤ (List.length z + 3) * (2 ^ 11 * List.length z ^ 2) ∧
            SizeGate.Word.verify SizeGate.Word.Kind.loop SizeGate.Mode.unary z u v = Bool.true
~~~

### SizeGate.Word.slides

~~~lean
SizeGate.Word.slides : ∀ (z : SizeGate.Tape),
  SizeGate.Gate (SizeGate.threshold SizeGate.slider) SizeGate.Mode.unary z ↔
    ∀ (u : Threshold.Bits),
      List.length u ≤ (List.length z + 3) * (2 ^ 64 * List.length z ^ 3) →
        ∃ v,
          List.length v ≤ (List.length z + 3) * (2 ^ 64 * List.length z ^ 3) ∧
            SizeGate.Word.verify SizeGate.Word.Kind.slide SizeGate.Mode.unary z u v = Bool.true
~~~

### SizeGate.Word.tight

~~~lean
SizeGate.Word.tight : ∀ (d : SizeGate.Word.Kind) {z : SizeGate.Tape} {t : SizeGate.Mode} {n k : Nat},
  SizeGate.parse t z = Option.some (n, k) →
    (SizeGate.Gate (SizeGate.threshold (SizeGate.Word.radius d)) t z ↔
      ∀ (u : Threshold.Bits),
        List.length u ≤ SizeGate.Word.block n * SizeGate.Word.cap d n →
          ∃ v,
            List.length v ≤ SizeGate.Word.block n * Min.min k (SizeGate.Word.cap d n) ∧
              SizeGate.Word.verify d t z u v = Bool.true)
~~~

### SizeGate.Word.unary_gate

~~~lean
SizeGate.Word.unary_gate : ∀ (d : SizeGate.Word.Kind) (z : SizeGate.Tape),
  let m := List.length z;
  let B := SizeGate.Word.cap d m;
  (SizeGate.Gate (SizeGate.threshold (SizeGate.Word.radius d)) SizeGate.Mode.unary z ↔
      SizeGate.Word.Quantified d SizeGate.Mode.unary z ((m + 3) * B)) ∧
    ∀ (u v : Threshold.Bits),
      (SizeGate.Word.execute d SizeGate.Mode.unary z u v).slots ≤ 2 * B ∧
        (SizeGate.Word.execute d SizeGate.Mode.unary z u v).calls ≤ 2 * B ∧
          SizeGate.Word.work d SizeGate.Mode.unary z u v ≤ m + 2 + ((m + 3) * (2 * B) + 2 * B + m * m * (2 * B + 1))
~~~

## geodesic

### Geo.arbitrarily_close

~~~lean
@Geo.arbitrarily_close : ∀ {n q : Nat},
  2 ≤ q → 256 * q ≤ n → ∃ S, Geo.Cloud n (Belt.fact q ^ q) S ∧ ∀ (L : Nat), 0 < L → Geo.Examples n (Belt.fact q ^ q) S L
~~~

### Geo.circuit_eq

~~~lean
@Geo.circuit_eq : ∀ {q : Nat} (a : Int) (p p' : Geo.Perm q) (z : Geo.XY),
  Geo.compose (Geo.stageOne a p) (Geo.stageTwo a p) z = Geo.compose (Geo.stageOne a p') (Geo.stageTwo a p') z
~~~

### Geo.circuit_md

~~~lean
@Geo.circuit_md : ∀ {q : Nat} (a : Int) (p : Geo.Perm q) (z : Geo.XY),
  (Geo.compose (Geo.stageOne a p) (Geo.stageTwo a p) z).cost =
    Geo.md z (Geo.compose (Geo.stageOne a p) (Geo.stageTwo a p) z).pos
~~~

### Geo.every_size

~~~lean
@Geo.every_size : ∀ {n : Nat},
  512 ≤ n →
    let q := n / 256;
    let N := Belt.fact q ^ q;
    0 < N ∧
      2 ^ Geo.inputBits n ≤ N ^ 6193152 ∧
        (∀ (w : Nat), 2 ^ w ≤ 2 * (n * n) → 2 ^ (w * (n * n)) ≤ N ^ 6193152) ∧ ∃ S, Geo.Hard n N S
~~~

### Geo.forced

~~~lean
@Geo.forced : ∀ {n q : Nat},
  2 ≤ q →
    256 * q ≤ n →
      ∃ S,
        Geo.Cloud n (Belt.fact q ^ q) S ∧
          ∀ (L : Nat),
            0 < L →
              ∀ (H : Belt.Reversed.Normal n → Nat),
                OptimalSearch.Admissible (Parking.RealEdge n) H L (Belt.Reversed.rowGoal n) →
                  (∀ (x : Parking.Box (Belt.Reversed.Number n)) (g h : Nat),
                      OptimalSearch.Walk (Parking.RealEdge n) S g x →
                        OptimalSearch.Walk (Parking.RealEdge n) x h (Belt.Reversed.rowGoal n) →
                          g + h = Geo.score n S → 0 < h → H x < L * h) →
                    ∀ (next : Parking.Box (Belt.Reversed.Number n) → List (Parking.Box (Belt.Reversed.Number n))),
                      OptimalSearch.Enumerates (Parking.RealEdge n) next →
                        ∀ (prune : Bool),
                          OptimalSearch.EveryRun (Parking.RealEdge n) next H L S (Belt.Reversed.rowGoal n) prune
                              (Belt.fact q ^ q) ∧
                            ∀ (d : Nat),
                              OptimalSearch.Exact (Parking.RealEdge n) S (Belt.Reversed.rowGoal n) d →
                                OptimalSearch.VerifyRuns next H L S (Belt.Reversed.rowGoal n) d prune (Belt.fact q ^ q)
~~~

### Geo.routes

~~~lean
@Geo.routes : ∀ {n q : Nat}, 2 ≤ q → 256 * q ≤ n → Geo.Network n q
~~~

## grid

### AIG.Frame.Work.counted

~~~lean
@AIG.Frame.Work.counted : ∀ {I G : Type} [inst : DecidableEq I] [inst_1 : DecidableEq G] (d : AIG.Circuit I G)
  (is : DirectedTRVB.Enum I) (gs : DirectedTRVB.Enum G) (z : I) (x : I → Bool),
  let b := AIG.Frame.blueprint d is gs z;
  let m := AIG.ports is gs;
  (AIG.Frame.Work.tally b x).sum ≤ 5400 * (m * m * (m * m))
~~~

### AIG.Frame.circuit_tree

~~~lean
@AIG.Frame.circuit_tree : ∀ {I G J : Type} [inst : DecidableEq I] [inst_1 : DecidableEq G] {d : AIG.Circuit I G}
  (l : AIG.Layers d) (is : DirectedTRVB.Enum I) (gs : DirectedTRVB.Enum G) (z : I) (i : Bool) (f : J → I)
  (a : J → Bool),
  let b := AIG.Frame.blueprint d is gs z;
  (∃ x, AIG.eval l x = Bool.true ∧ x z = i ∧ ∀ (j : J), x (f j) = a j) ↔
    ∃ vs, Junction.Tree b.panel.net (b.panel.remaining i) vs ∧ ∀ (j : J) (t : Bool), b.panel.tag (f j, t) ∈ vs ↔ t = a j
~~~

### Grid.Census.correct

~~~lean
@Grid.Census.correct : ∀ {m q a : Nat} (t : Grid.Census.ListOf m q a) (c : Grid.Census.Process m q),
  let d := Grid.Census.result t c;
  d.Legal (Grid.Census.width m q) ∧
    (∀ (A : Physical.Pos d.n → Physical.Pos d.n),
        d.fill A → ∃ i, PuzzleLogic.Via d.blank A i ∧ PuzzleLogic.Must d.blank A i) ∧
      ∀ (k : Nat),
        (Grid.Census.tally d PuzzleLogic.Via k ↔ PuzzleLogic.Number (Grid.Census.accepts t c) k) ∧
          (Grid.Census.tally d PuzzleLogic.Must k ↔ PuzzleLogic.Number (Grid.Census.accepts t c) k)
~~~

### Grid.Census.graph_count

~~~lean
@Grid.Census.graph_count : ∀ {m q a : Nat} (c : Bool) (t : Grid.Census.ListOf m q a) (out : Grid.Census.Process m q),
  let o := Grid.Census.graphs c t out;
  o.Legal (Grid.Census.width m q) ∧
    Grid.Census.TwoSides c o ∧
      ∀ (k : Nat), Grid.Census.graphTally o c k ↔ PuzzleLogic.Number (Grid.Census.accepts t out) k
~~~

### Grid.Census.graphs

~~~lean
@Grid.Census.graphs : {m q a : Nat} → Bool → Grid.Census.ListOf m q a → Grid.Census.Process m q → Grid.Offer
~~~

### Grid.Compass.force

~~~lean
@Grid.Compass.force : ∀ {k a : Nat} (tree : PuzzleLogic.Questions (Fin a) Empty k) (out : SwitchCost.Bits k → Bool),
  let u := Grid.direct (PuzzleLogic.choiceForm tree out);
  Grid.Complete u ∧
    Grid.Compass.Forced u (out (PuzzleLogic.honest (PuzzleLogic.npTree tree))) (PuzzleLogic.bestCost tree)
~~~

### Grid.Decoding.extract_timed

~~~lean
@Grid.Decoding.extract_timed : ∀ {m r : Nat} (f : PuzzleLogic.Statement m (Fin r)) (z : SwitchCost.Bits m)
  (w : List (Physical.Pos (Grid.compile f).side)),
  (Grid.compile f).rule.valid ((Grid.compile f).board z) w →
    w.length ≤ (Grid.compile f).base + 2 * m →
      let ans := Grid.Decoding.timed f z w;
      ans.cost ≤ Grid.Decoding.rate (Grid.degreeFive m r (PuzzleLogic.Form.size f)) (m + r) ∧
        ∃ q y,
          ans.out = Grid.Decoding.flatten (q, y) ∧
            PuzzleLogic.Holds f q y ∧ (Grid.compile f).base + 2 * SwitchCost.distance z q ≤ w.length
~~~

### Grid.Dense.Blur.robust_sharp

~~~lean
@Grid.Dense.Blur.robust_sharp : ∀ {m a b : Nat} {p : PuzzleLogic.Panel (Grid.Dense.width m)},
  0 < m →
    Grid.Dense.Landscape p →
      a < b →
        ∀ (k : Nat),
          k + 1 ≤ 2 ^ m →
            ∃ ds,
              ds.length = 2 ^ m ∧
                ∀ (o : Grid.Dense.Window.Oracle m),
                  Grid.Dense.Blur.Fits p a b o → ∀ (t : SwitchCost.Bits m), k + 1 ≤ Grid.Dense.Blur.total p.base o t ds
~~~

### Grid.Dense.Blur.sharp

~~~lean
Grid.Dense.Blur.sharp : ∀ (m K : Nat),
  ∃ gs,
    gs.length = 2 ^ m ∧ ∀ (t : SwitchCost.Bits m) (f : Grid.Dense.Window.Profile m), 1 ≤ Grid.Dense.Blur.wins K gs t f
~~~

### Grid.Dense.Sample.rare

~~~lean
Grid.Dense.Sample.rare : ∀ (m : Nat),
  4 ^ m * Grid.Dense.Sample.mass m (Grid.Dense.length m) Grid.Dense.Sample.danger ≤
    3 ^ m * (2 ^ m) ^ Grid.Dense.length m
~~~

### Grid.Duo.all_inputs

~~~lean
@Grid.Duo.all_inputs : ∀ {n : Nat} (β : Physical.Pos n) (p q : Physical.Board n) (i : Bool),
  let L := Physical.Sync.limit n;
  L ≤ 2 ^ 64 * (n + 1) ^ 3 ∧
    PuzzleLogic.ChallengeSize n L = (n + n) * n * n + (1 + (n + n)) * L ∧
      (PuzzleLogic.Common β (PuzzleLogic.Filled p q) i ↔
          ∀ (c : SwitchCost.Bits (PuzzleLogic.ChallengeSize n L)),
            ∃ z, PuzzleLogic.commonTest β L p q i c z = Bool.true) ∧
        (Grid.Duo.CommonMust β (PuzzleLogic.Filled p q) i ↔
            ∀ (c : SwitchCost.Bits (PuzzleLogic.ChallengeSize n L)),
              ∃ z, Grid.Duo.forceTest β L p q i c z = Bool.true) ∧
          ((∃ d, PuzzleLogic.Common β (PuzzleLogic.Filled p q) d) ↔
              ∀ (c : SwitchCost.Bits (PuzzleLogic.ChallengeSize n L + PuzzleLogic.ChallengeSize n L)),
                ∃ z, PuzzleLogic.sharedTest β L p q c z = Bool.true) ∧
            ((∃ d, Grid.Duo.CommonMust β (PuzzleLogic.Filled p q) d) ↔
              ∀ (c : SwitchCost.Bits (PuzzleLogic.ChallengeSize n L + PuzzleLogic.ChallengeSize n L)),
                ∃ z, Grid.Duo.forceEither β L p q c z = Bool.true)
~~~

### Grid.Duo.hidden_upper

~~~lean
@Grid.Duo.hidden_upper : ∀ {n : Nat} {β : Physical.Pos n} {p q : Physical.Board n},
  (∃ D, Grid.Duo.Level β (PuzzleLogic.Filled p q) D) →
    ∀ (i : Option Bool) (dist reject : Nat → Bool),
      (∀ (k : Nat), dist k = Bool.true ↔ ∃ z, Grid.Duo.ask β p q (Physical.Sync.limit n) k z = Bool.true) →
        (∀ (k : Nat), reject k = Bool.true ↔ ∃ z, Grid.Duo.agree β p q (Physical.Sync.limit n) k i z = Bool.false) →
          let z := Grid.Duo.procedure (Physical.Sync.limit n) dist reject;
          (z.fst = Bool.true ↔ Grid.Duo.required (Grid.Duo.CommonMust β (PuzzleLogic.Filled p q)) i) ∧
            (Grid.Duo.Unanimous β (PuzzleLogic.Filled p q) →
                (z.fst = Bool.true ↔ Grid.Duo.required (PuzzleLogic.Common β (PuzzleLogic.Filled p q)) i)) ∧
              z.snd.length ≤ (Physical.Sync.limit n).log2 + 3
~~~

### Grid.Duo.unknown

~~~lean
@Grid.Duo.unknown : ∀ {n L : Nat} {β : Physical.Pos n} {p q : Physical.Board n},
  PuzzleLogic.Cap (PuzzleLogic.ordinary β) L →
    (∃ D, Grid.Duo.Level β (PuzzleLogic.Filled p q) D) →
      ∀ (i : Option Bool) (dist reject : Nat → Bool),
        (∀ (k : Nat), dist k = Bool.true ↔ ∃ z, Grid.Duo.ask β p q L k z = Bool.true) →
          (∀ (k : Nat), reject k = Bool.true ↔ ∃ z, Grid.Duo.agree β p q L k i z = Bool.false) →
            ((Grid.Duo.procedure L dist reject).fst = Bool.true ↔
                Grid.Duo.required (Grid.Duo.CommonMust β (PuzzleLogic.Filled p q)) i) ∧
              (Grid.Duo.procedure L dist reject).snd.length ≤ L.log2 + 3
~~~

### Grid.Realization.Ledger.must

~~~lean
@Grid.Realization.Ledger.must : ∀ {m δ : Nat} {Y : Type} {R : SwitchCost.Bits m → Y → Prop} {side : Y → Bool}
  {p : PuzzleLogic.Panel m},
  Grid.Realization.Ledger p δ R side →
    PuzzleLogic.Feasible R →
      ∀ (z : SwitchCost.Bits m) (i : Bool),
        PuzzleLogic.Must p.blank (p.board z) i ↔
          ∀ (q : SwitchCost.Bits m) (y : Y), Grid.Realization.Minimum R side p.base δ z q y → side y = i
~~~

### Grid.Realization.Ledger.over

~~~lean
@Grid.Realization.Ledger.over : ∀ {m δ : Nat} {Y : Type} {R : SwitchCost.Bits m → Y → Prop} {side : Y → Bool}
  {p : PuzzleLogic.Panel m},
  Grid.Realization.Ledger p δ R side →
    ∀ (z : SwitchCost.Bits m), ¬PuzzleLogic.Feasible R ↔ ¬PuzzleLogic.Within p.rule (p.board z) (p.base + 2 * (m + δ))
~~~

### Grid.Realization.Ledger.unpack

~~~lean
@Grid.Realization.Ledger.unpack : ∀ {m δ : Nat} {Y : Type} {R : SwitchCost.Bits m → Y → Prop} {side : Y → Bool}
  {p : PuzzleLogic.Panel m},
  Grid.Realization.Ledger p δ R side →
    PuzzleLogic.Feasible R →
      ∀ (z : SwitchCost.Bits m) (qs : List (Physical.Pos p.side)),
        PuzzleLogic.Optimal p.rule (p.board z) qs →
          ∃ q y,
            Grid.Realization.Minimum R side p.base δ z q y ∧
              qs.length = Grid.Realization.price p.base δ z q (side y) ∧ PuzzleLogic.OnlySide p.blank qs (side y)
~~~

### Grid.Realization.Ledger.via

~~~lean
@Grid.Realization.Ledger.via : ∀ {m δ : Nat} {Y : Type} {R : SwitchCost.Bits m → Y → Prop} {side : Y → Bool}
  {p : PuzzleLogic.Panel m},
  Grid.Realization.Ledger p δ R side →
    PuzzleLogic.Feasible R →
      ∀ (z : SwitchCost.Bits m) (i : Bool),
        PuzzleLogic.Via p.blank (p.board z) i ↔ ∃ q y, Grid.Realization.Minimum R side p.base δ z q y ∧ side y = i
~~~

### Grid.Realization.Ledger.within

~~~lean
@Grid.Realization.Ledger.within : ∀ {m δ : Nat} {Y : Type} {R : SwitchCost.Bits m → Y → Prop} {side : Y → Bool}
  {p : PuzzleLogic.Panel m},
  Grid.Realization.Ledger p δ R side →
    ∀ (z : SwitchCost.Bits m) (L : Nat),
      L ≤ p.base + 2 * (m + δ) →
        (PuzzleLogic.Within p.rule (p.board z) L ↔ ∃ q y, R q y ∧ Grid.Realization.price p.base δ z q (side y) ≤ L)
~~~

### Grid.Realization.realization

~~~lean
@Grid.Realization.realization : ∀ {m δ r : Nat} (f : PuzzleLogic.Form (PuzzleLogic.Raw m r)) (low : δ ≤ 1),
  let p := Grid.Realization.make f low;
  p.side ≤ Grid.degreeFive m r f.size ∧ Grid.Realization.Ledger p δ (PuzzleLogic.Directed f) Prod.fst
~~~

### Grid.Round.count

~~~lean
@Grid.Round.count : ∀ {m s : Nat} (t : SwitchCost.Bits s) (f : PuzzleLogic.Statement m (Fin s)) (k : Nat),
  PuzzleLogic.Number (Grid.Round.wins (Grid.Round.build t f)) k ↔
    PuzzleLogic.Number (fun x => PuzzleLogic.quantified t (PuzzleLogic.Holds f x)) k
~~~

### Grid.Round.leaf

~~~lean
@Grid.Round.leaf : ∀ {m s : Nat} (t : SwitchCost.Bits s) (f : PuzzleLogic.Statement m (Fin s)) (x : SwitchCost.Bits m)
  (a b : SwitchCost.Bits s),
  let p := Grid.Round.build t f;
  let A := Grid.Round.play p x a b;
  let test := PuzzleLogic.Holds f x (PuzzleLogic.mergeRoles t a b);
  (PuzzleLogic.Within p.rule A p.base ↔ test) ∧
    (PuzzleLogic.Exact p.rule A p.base ↔ test) ∧ (PuzzleLogic.Exact p.rule A (p.base + 2) ↔ ¬test)
~~~

### Grid.Round.setup

~~~lean
@Grid.Round.setup : ∀ {m s : Nat} (t : SwitchCost.Bits s) (f : PuzzleLogic.Statement m (Fin s)),
  let p := Grid.Round.build t f;
  p.side ≤ Grid.degreeFive (m + (s + s) + 1) 0 (PuzzleLogic.Form.size f + 2) ∧
    Grid.Complete p ∧
      PuzzleLogic.Cube (fun y => p.board (PuzzleLogic.cmd y)) (p.items PuzzleLogic.zero1) ∧
        PuzzleLogic.Number (p.items PuzzleLogic.zero1) (2 ^ (m + (s + s))) ∧
          PuzzleLogic.Number
            (fun w =>
              p.board (PuzzleLogic.cmd (PuzzleLogic.zeros (m + (s + s)))) w ≠
                p.board (PuzzleLogic.cmd (PuzzleLogic.ones (m + (s + s)))) w)
            (3 * (m + (s + s)))
~~~

### Grid.Round.winning

~~~lean
@Grid.Round.winning : ∀ {m s : Nat} (t : SwitchCost.Bits s) (f : PuzzleLogic.Statement m (Fin s))
  (x : SwitchCost.Bits m), Grid.Round.wins (Grid.Round.build t f) x ↔ PuzzleLogic.quantified t (PuzzleLogic.Holds f x)
~~~

### Grid.Space.fixed_corner

~~~lean
@Grid.Space.fixed_corner : ∀ {n r : Nat} {β : Physical.Pos n} {P Q : Physical.Board n},
  PuzzleLogic.Perm P →
    PuzzleLogic.Perm Q →
      P β = β →
        Q β = β →
          (∀ (A : Physical.Pos n → Physical.Pos n),
              PuzzleLogic.Filled P Q A → PuzzleLogic.Reach (PuzzleLogic.ordinary β) A) →
            PuzzleLogic.Number (fun i => P i ≠ Q i) r →
              ∃ s, 3 * s ≤ r ∧ PuzzleLogic.Number (PuzzleLogic.Filled P Q) (2 ^ s)
~~~

### Grid.Space.sharp

~~~lean
@Grid.Space.sharp : ∀ {m r : Nat} (f : PuzzleLogic.Statement m (Fin r)),
  let p := Grid.compile f;
  let L := p.board (PuzzleLogic.zeros m);
  let R := p.board (PuzzleLogic.ones m);
  PuzzleLogic.Perm L ∧
    PuzzleLogic.Perm R ∧
      Grid.Space.Good p.blank L R ∧
        PuzzleLogic.Number (fun x => L x ≠ R x) (3 * m) ∧ PuzzleLogic.Number (PuzzleLogic.Filled L R) (2 ^ m)
~~~

### Grid.answer_np

~~~lean
@Grid.answer_np : ∀ {s a : Nat} (p : PuzzleLogic.Questions (Fin a) Empty s),
  let d := Grid.compile (PuzzleLogic.npNet p);
  PuzzleLogic.Exact d.rule (d.board (PuzzleLogic.zeros (PuzzleLogic.maxAnswer s)))
    (d.base + 2 * (PuzzleLogic.maxAnswer s - PuzzleLogic.rank (PuzzleLogic.honest (PuzzleLogic.npTree p))))
~~~

### Grid.answer_sigma

~~~lean
@Grid.answer_sigma : ∀ {s a b : Nat} (p : PuzzleLogic.Questions (Fin a) (Fin b) s),
  let d := Grid.compile (PuzzleLogic.sigmaNet p);
  PuzzleLogic.Worst d.rule (d.items (PuzzleLogic.zeros (PuzzleLogic.maxAnswer s)))
    (d.base + 2 * PuzzleLogic.rank (PuzzleLogic.honest (PuzzleLogic.sigmaTree p)))
~~~

### Grid.compileCount

~~~lean
@Grid.compileCount : ∀ {s a : Nat} (f : PuzzleLogic.Statement s (Fin a)) (k : Nat),
  let u := Grid.compile (PuzzleLogic.guardForm f);
  let C := u.items PuzzleLogic.zero1;
  (PuzzleLogic.Number (fun p => C p ∧ PuzzleLogic.Reach u.rule p ∧ PuzzleLogic.Within u.rule p u.base) k ↔
      PuzzleLogic.Number (fun x => ∃ y, PuzzleLogic.Holds f x y) k) ∧
    (PuzzleLogic.Number (fun p => C p ∧ PuzzleLogic.Reach u.rule p ∧ ¬PuzzleLogic.Within u.rule p u.base) k ↔
      PuzzleLogic.Number (fun x => ¬∃ y, PuzzleLogic.Holds f x y) k)
~~~

### Grid.compileD2

~~~lean
@Grid.compileD2 : ∀ {s a b t : Nat} (F : PuzzleLogic.Statement s (Fin a)) (G : PuzzleLogic.Statement t (Fin b)),
  let u := Grid.compile (PuzzleLogic.dualNet (PuzzleLogic.Indexing.fin a) (PuzzleLogic.Indexing.fin b) F G);
  PuzzleLogic.Worst u.rule (u.items (PuzzleLogic.zeros 2)) (u.base + 2) ↔
    PuzzleLogic.AllYes (PuzzleLogic.runForm F) ∧ ¬PuzzleLogic.AllYes (PuzzleLogic.runForm G)
~~~

### Grid.compileDP

~~~lean
@Grid.compileDP : ∀ {a b : Nat} (f : PuzzleLogic.Form (Fin a)) (g : PuzzleLogic.Form (Fin b)),
  let u := Grid.compile (PuzzleLogic.Builder.twoFormula f g);
  PuzzleLogic.Exact u.rule (u.board PuzzleLogic.zero2) (u.base + 2) ↔
    (∃ y, PuzzleLogic.sat f y) ∧ ¬∃ z, PuzzleLogic.sat g z
~~~

### Grid.compileGame

~~~lean
@Grid.compileGame : ∀ {s : Nat} (t : SwitchCost.Bits s) (f : PuzzleLogic.Form (Fin s)),
  let u := Grid.compile (PuzzleLogic.Builder.gameNet t f);
  (PuzzleLogic.alternating s fun x y =>
      PuzzleLogic.Within u.rule (u.board (PuzzleLogic.cmd (PuzzleLogic.cat x y))) u.base) ↔
    PuzzleLogic.quantified t (PuzzleLogic.sat f)
~~~

### Grid.compileMaxMin

~~~lean
@Grid.compileMaxMin : ∀ {s a m : Nat} {H : SwitchCost.Bits s → SwitchCost.Bits a → Prop}
  {c : SwitchCost.Bits s → SwitchCost.Bits a → Nat} {f : PuzzleLogic.CostGraph s m (Fin a)},
  PuzzleLogic.Represents f H c →
    (∀ (x : SwitchCost.Bits s) (y : SwitchCost.Bits a), H x y → c x y ≤ m) →
      (∀ (x : SwitchCost.Bits s), ∃ y, H x y) →
        ∀ {v : Nat},
          PuzzleLogic.MaxMin H c v →
            let u := Grid.compile (PuzzleLogic.matrixNet (PuzzleLogic.Indexing.fin a) f);
            PuzzleLogic.Worst u.rule (u.items (PuzzleLogic.zeros m)) (u.base + 2 * v)
~~~

### Grid.compileWorst

~~~lean
@Grid.compileWorst : ∀ {s a : Nat} (f : PuzzleLogic.Statement s (Fin a)),
  let u := Grid.compile (PuzzleLogic.guardForm f);
  let C := u.items PuzzleLogic.zero1;
  (PuzzleLogic.WorstLE u.rule C u.base ↔ ∀ (x : SwitchCost.Bits s), ∃ y, PuzzleLogic.Holds f x y) ∧
    (¬PuzzleLogic.WorstLE u.rule C u.base ↔ ∃ x, ∀ (y : Fin a → Bool), ¬PuzzleLogic.Holds f x y) ∧
      (PuzzleLogic.Worst u.rule C u.base ↔ ∀ (x : SwitchCost.Bits s), ∃ y, PuzzleLogic.Holds f x y) ∧
        (PuzzleLogic.Worst u.rule C (u.base + 2) ↔ ∃ x, ∀ (y : Fin a → Bool), ¬PuzzleLogic.Holds f x y) ∧
          PuzzleLogic.Number C (2 ^ s) ∧
            ∀ (A : Physical.Pos u.side → Physical.Pos u.side), C A → PuzzleLogic.Reach u.rule A ∧ A u.blank = u.blank
~~~

### Grid.rapid

~~~lean
@Grid.rapid : ∀ {m r : Nat} (f : PuzzleLogic.Statement m (Fin r)),
  let t := Grid.compilation f;
  t.n ≤ Grid.degreeFive m r (PuzzleLogic.Form.size f) ∧
    t.fast.out = Grid.issue f ∧ t.fast.cost ≤ Grid.StaticPrint.linearBudget t.n
~~~

### Physical.Sync.all_caps

~~~lean
@Physical.Sync.all_caps : ∀ {n : Nat} (β : Physical.Pos n),
  PuzzleLogic.Cap (PuzzleLogic.ordinary β) (Physical.Sync.limit n) ∧
    PuzzleLogic.Cap (PuzzleLogic.physical β) (Physical.Sync.limit n)
~~~

### TileNet.Answers.board_only

~~~lean
@TileNet.Answers.board_only : ∀ {m a : Nat} (q : Fin m → PuzzleLogic.Form (Fin a)) (g : PuzzleLogic.Form (Fin m))
  {y : SwitchCost.Bits m},
  TileNet.Answers.Honest q y →
    let r := (TileNet.Answers.puzzle q g).restore;
    TileNet.Tie.Disconnected r.blank r.board ↔ PuzzleLogic.sat g y
~~~

### TileNet.Double.combined

~~~lean
@TileNet.Double.combined : ∀ {I : Type} [inst : DecidableEq I] (f g : PuzzleLogic.Form I),
  let r := (TileNet.Double.puzzle f g).restore;
  (TileNet.Ends.Question r.blank r.board r.path ↔ (∃ x, PuzzleLogic.sat f x) ∧ ¬∃ x, PuzzleLogic.sat g x) ∧
    (TileNet.Ends.Question r.blank r.board r.path ↔
      TileNet.Ends.Positive r.blank r.board r.path ∧ ¬TileNet.Ends.Negative r.blank r.board r.path)
~~~

### TileNet.Ends.connected_cost

~~~lean
@TileNet.Ends.connected_cost : ∀ {n : Nat} {β : Physical.Pos n} {A : Physical.Board n} {w : List (Physical.Pos n)},
  PuzzleLogic.Corner β →
    A β = β →
      PuzzleLogic.Optimal (PuzzleLogic.ordinary β) A w →
        ∀ {u : List (Physical.Pos n)},
          PuzzleLogic.Optimal (PuzzleLogic.ordinary β) A u →
            (TileNet.Tie.Connected β A w u ↔
              w = u ∨
                TileNet.Tie.Edge β w u ∨
                  ∃ v,
                    PuzzleLogic.Optimal (PuzzleLogic.ordinary β) A v ∧ TileNet.Tie.Edge β w v ∧ TileNet.Tie.Edge β v u)
~~~

### TileNet.Formula.accepts

~~~lean
@TileNet.Formula.accepts : ∀ {I : Type} [inst : DecidableEq I] (q : PuzzleLogic.Form I),
  (∃ x, AIG.eval (TileNet.Formula.chip q).schedule x = Bool.true) ↔ ∃ y, PuzzleLogic.sat q y
~~~

### TileNet.Formula.charged

~~~lean
@TileNet.Formula.charged : ∀ {I : Type} [inst : DecidableEq I] (q : PuzzleLogic.Form I),
  (TileNet.Formula.run q).fst = TileNet.Formula.puzzle q ∧
    (TileNet.Formula.graphCharge q).sum ≤ TileNet.Formula.graphLimit q.size ∧
      4 * (TileNet.Formula.run q).snd ≤
          (TileNet.Formula.puzzle q).n * (TileNet.Formula.puzzle q).n *
            ((TileNet.Formula.puzzle q).n * (TileNet.Formula.puzzle q).n + 8) ∧
        (TileNet.Replay.check (TileNet.Formula.run q).fst).fst = Bool.true ∧
          (TileNet.Replay.check (TileNet.Formula.run q).fst).snd ≤ TileNet.Replay.limit (TileNet.Formula.puzzle q).n
~~~

### TileNet.Formula.large_instances

~~~lean
TileNet.Formula.large_instances : ∀ (t : Nat),
  let q := TileNet.Formula.chain t;
  let r := (TileNet.Formula.puzzle q).restore;
  t < r.n ∧
    r.Valid True ∧
      TileNet.Separation.Separated r.blank r.board r.path q.size ∧
        TileNet.Formula.Quadratic r.blank r.board r.path ∧
          ∃ u, (PuzzleLogic.ordinary r.blank).valid r.board u ∧ u.length < r.path.length
~~~

### TileNet.Formula.plateau

~~~lean
@TileNet.Formula.plateau : ∀ {I : Type} [inst : DecidableEq I] (q : PuzzleLogic.Form I),
  let r := (TileNet.Formula.puzzle q).restore;
  r.Valid (∃ x, PuzzleLogic.sat q x) ∧
    (∀ (k : Nat),
        TileNet.Plateau.Improve r.blank r.board r.path k ↔ (∃ x, PuzzleLogic.sat q x) ∧ r.path.length ≤ k + 1) ∧
      ∃ D,
        TileNet.Formula.Large q.size r.n D ∧
          ∀ (u : List (Physical.Pos r.n)),
            TileNet.Plateau.Reach r.path (TileNet.Plateau.Band r.blank r.board r.path.length)
                (TileNet.Plateau.Near r.blank r.board D) u →
              u.length = r.path.length
~~~

### TileNet.Formula.reconfiguration

~~~lean
@TileNet.Formula.reconfiguration : ∀ {I : Type} [inst : DecidableEq I] (q : PuzzleLogic.Form I),
  let r := (TileNet.Formula.equalPuzzle q).restore;
  TileNet.Tie.Cliques r.blank r.board r.path (∃ x, PuzzleLogic.sat q x)
~~~

### TileNet.Formula.terminals

~~~lean
@TileNet.Formula.terminals : ∀ {I : Type} [inst : DecidableEq I] (q : PuzzleLogic.Form I),
  AIG.ports (TileNet.Formula.rows q) (TileNet.Formula.columns q) ≤ 66 + 159 * q.size
~~~

### TileNet.Plateau.existential

~~~lean
@TileNet.Plateau.existential : ∀ {n : Nat} {β : Physical.Pos n} {A : Physical.Board n} {w : List (Physical.Pos n)},
  A β = β →
    (PuzzleLogic.ordinary β).valid A w →
      4 ≤ w.length →
        (TileNet.Plateau.Improve β A w (w.length - 1) ↔ ∃ u, (PuzzleLogic.ordinary β).valid A u ∧ u.length < w.length)
~~~

### Upper.Forge.Factory.measured_bound

~~~lean
@Upper.Forge.Factory.measured_bound : ∀ {r : Grid.Kit} {n : Nat} {i : Bool} {vs : List Nat} {β : Physical.Pos n}
  (a : Upper.Forge.Factory r),
  Upper.Forge.Spec r n →
    Upper.Forge.Named r →
      Upper.Forge.Alternating r →
        Physical.emb β = Physical.corner0 →
          Junction.Tree r.g (r.plan.remaining i) vs →
            let z := a.measured i vs β;
            z.cost ≤ 60 * ((n * n + 1) * (n * n + 1) * (n * n + 1)) ∧
              Physical.Walk β (a.kit.raw.paint β) β z.out id β ∧
                z.out.length = a.kit.plan.cost i vs ∧
                  z.out.length + 2 + 2 * a.kit.plan.marks.length ≤ 2 * (n * n) ∧
                    Physical.BothEnds β z.out i ∧ ¬(Physical.sideStep !i) ∈ List.map Physical.emb (β :: z.out)
~~~

### Upper.Forge.Survey.bills_bound

~~~lean
@Upper.Forge.Survey.bills_bound : ∀ {s : Upper.Forge.Survey} {r : Grid.Kit} {n : Nat},
  Upper.Forge.Spec r n →
    Upper.Rates.sum (s.bothSlots r) r.ids ≤ n * n → Upper.Rates.sum (s.bills r) r.ids ≤ Upper.Forge.Survey.price n
~~~

## layout

### TileNet.Frame.bounded_bare

~~~lean
@TileNet.Frame.bounded_bare : ∀ {s : Nat} {a : Tiles.Map} {I G B : Type} [inst : DecidableEq I] [inst_1 : DecidableEq G]
  [inst_2 : DecidableEq B] {d : AIG.Circuit I G} {is : DirectedTRVB.Enum (Option I)} {gs : DirectedTRVB.Enum (Option G)}
  {f : ArcNet.Network B} {φ : AIG.Vertex (Option I) (Option G) → B} (l : AIG.Layers d)
  (p : AIG.Frame.Program (AIG.Guard.circuit d) is gs Option.none f φ),
  TileNet.Layout (AIG.Frame.data p) (TileNet.Frame.Diagram p) Bool.true a →
    a.Verified (↑s) DirectedTRVB.P DirectedTRVB.Q →
      a.Fibers DirectedTRVB.P DirectedTRVB.Q (DirectedTRVB.rest (AIG.Frame.data p)) →
        TileNet.Frame.Bounded (TileNet.span (AIG.Frame.data p) 0 s) (∃ x, AIG.eval l x = Bool.true)
~~~

### TileNet.Frame.standard_bare

~~~lean
@TileNet.Frame.standard_bare : ∀ {I G B : Type} [inst : DecidableEq I] [inst_1 : DecidableEq G] [inst_2 : DecidableEq B]
  {d : AIG.Circuit I G} {is : DirectedTRVB.Enum (Option I)} {gs : DirectedTRVB.Enum (Option G)} {f : ArcNet.Network B}
  {φ : AIG.Vertex (Option I) (Option G) → B} {a : Tiles.Map} {s : Nat} (l : AIG.Layers d)
  (p : AIG.Frame.Program (AIG.Guard.circuit d) is gs Option.none f φ),
  TileNet.Layout (AIG.Frame.data p) (TileNet.Frame.Diagram p) Bool.true a →
    a.Verified (↑s) DirectedTRVB.P DirectedTRVB.Q →
      a.Fibers DirectedTRVB.P DirectedTRVB.Q (DirectedTRVB.rest (AIG.Frame.data p)) →
        TileNet.Frame.Small (TileNet.span (AIG.Frame.data p) 0 s) (∃ x, AIG.eval l x = Bool.true)
~~~

### Tiles.Job.compile

~~~lean
@Tiles.Job.compile : ∀ {W : Type} [inst : DecidableEq W] (u : DirectedTRVB.Enum W) {d : DirectedTRVB.Digraph W}
  {a : RibbonLayout.Drawing W} {m : Int} (h : a.Valid d m) (o : a.RootOrder),
  let b := Tiles.Job.layout u h o;
  b.Verified (2 * m) DirectedTRVB.P DirectedTRVB.Q ∧
    b.Fibers DirectedTRVB.P DirectedTRVB.Q (DirectedTRVB.rest u) ∧
      (∀ (v : Nat), b.real v ↔ DirectedTRVB.real u v) ∧
        ∀ (cost : Nat → Nat) (v : Nat),
          b.real v → Junction.within ((DirectedTRVB.net u d Bool.true cost).legs v) (b.hub v).ids
~~~

### Tiles.Job.traceable

~~~lean
@Tiles.Job.traceable : ∀ {W : Type} [inst : DecidableEq W] (j : Tiles.Job W) (b : TileCharge.Cell) (i : Nat),
  i ∈ (j.picture.tile b).nums → j.Back (b, i)
~~~

## loop

### LoopLock.Compare.cmp_adjacent

~~~lean
@LoopLock.Compare.cmp_adjacent : ∀ {xs ys : List LoopLock.SAT.Raw} (p : LoopLock.Compare.Proper xs)
  (q : LoopLock.Compare.Proper ys),
  let d := LoopLock.distance (LoopLock.Compare.n xs ys) (LoopLock.Compare.board xs ys) ⋯;
  let k := LoopLock.distance (LoopLock.Compare.n xs ys) (LoopLock.Compare.next xs ys) ⋯;
  (k + 1 = d ↔ LoopLock.Compare.uCount ys ≤ LoopLock.Compare.uCount xs) ∧
    (k = d + 1 ↔ LoopLock.Compare.uCount xs < LoopLock.Compare.uCount ys)
~~~

### LoopLock.Compare.cmp_exact

~~~lean
@LoopLock.Compare.cmp_exact : ∀ {xs ys : List LoopLock.SAT.Raw} (p : LoopLock.Compare.Proper xs)
  (q : LoopLock.Compare.Proper ys),
  ↑(LoopLock.distance (LoopLock.Compare.n xs ys) (LoopLock.Compare.board xs ys) ⋯) =
    (3 * ↑(LoopLock.Compare.cap xs ys) - 2) * ↑(LoopLock.Compare.cv xs ys).length +
      2 * ↑(xs.length + ys.length + Max.max (LoopLock.Compare.uCount xs + 1) (LoopLock.Compare.uCount ys))
~~~

### LoopLock.Compare.cmp_first

~~~lean
@LoopLock.Compare.cmp_first : ∀ {xs ys : List LoopLock.SAT.Raw},
  LoopLock.Compare.Proper xs →
    LoopLock.Compare.Proper ys →
      (LoopLock.Sharp.starts (LoopLock.Compare.n xs ys) (LoopLock.Compare.board xs ys) (LoopLock.Compare.step xs ys) ↔
        LoopLock.Compare.uCount ys ≤ LoopLock.Compare.uCount xs)
~~~

### LoopLock.Compare.exact_count

~~~lean
@LoopLock.Compare.exact_count : ∀ {xs : List LoopLock.SAT.Raw} (p : LoopLock.Compare.Proper xs),
  ↑(LoopLock.distance (LoopLock.Compare.countN xs) (LoopLock.Compare.countP xs) ⋯) =
    10 * ↑(LoopLock.Compare.stack xs).vs.length + 2 * ↑xs.length + 2 * ↑(LoopLock.Compare.uCount xs)
~~~

### LoopLock.SAT.pack_size

Also in / 其他分组　torus

~~~lean
@LoopLock.SAT.pack_size : ∀ {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs → List.length (LoopLock.SAT.pack cs) ≤ LoopLock.SAT.maxOutput (List.length cs)
~~~

### LoopLock.SAT.packed_optimal

Also in / 其他分组　torus

~~~lean
@LoopLock.SAT.packed_optimal : ∀ {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    let z := LoopLock.SAT.unpack (LoopLock.SAT.pack cs);
    LoopLock.Optimal z.n z.position z.word ↔ ¬LoopLock.SAT.RawSat cs
~~~

### LoopLock.SAT.packed_threshold

Also in / 其他分组　torus

~~~lean
@LoopLock.SAT.packed_threshold : ∀ {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    let z := LoopLock.SAT.unpack (LoopLock.SAT.pack cs);
    LoopLock.AtMost z.n z.position z.threshold ↔ LoopLock.SAT.RawSat cs
~~~

### LoopLock.Sharp.proper_subwords

~~~lean
@LoopLock.Sharp.proper_subwords : ∀ {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs → LoopLock.Sharp.ProperGeodesic (LoopLock.Sharp.strongN cs) (LoopLock.Sharp.strongWord cs)
~~~

### LoopLock.Sharp.strong_distance

Also in / 其他分组　torus

~~~lean
@LoopLock.Sharp.strong_distance : ∀ {cs : LoopLock.SAT.Raw} (h : LoopLock.SAT.Three cs),
  (↑(LoopLock.distance (LoopLock.Sharp.strongN cs) (LoopLock.Sharp.strongP cs) ⋯) = LoopLock.Sharp.strongK cs ↔
      LoopLock.SAT.RawSat cs) ∧
    (↑(LoopLock.distance (LoopLock.Sharp.strongN cs) (LoopLock.Sharp.strongP cs) ⋯) = LoopLock.Sharp.strongK cs + 2 ↔
      ¬LoopLock.SAT.RawSat cs)
~~~

### LoopLock.Sharp.strong_optimal

~~~lean
@LoopLock.Sharp.strong_optimal : ∀ {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    (LoopLock.Optimal (LoopLock.Sharp.strongN cs) (LoopLock.Sharp.strongP cs) (LoopLock.Sharp.strongWord cs) ↔
      ¬LoopLock.SAT.RawSat cs)
~~~

### LoopLock.Sharp.strong_size

~~~lean
@LoopLock.Sharp.strong_size : ∀ {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    0 ≤ LoopLock.Sharp.strongK cs ∧
      LoopLock.Sharp.strongK cs + 2 < LoopLock.Sharp.strongN cs ∧
        LoopLock.Sharp.strongN cs ≤ 1620 * ↑(List.length cs) + 676
~~~

### LoopLock.Sparse.pack_size

Also in / 其他分组　torus

~~~lean
@LoopLock.Sparse.pack_size : ∀ {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs → List.length (LoopLock.Sparse.pack cs) ≤ LoopLock.Sparse.maxOutput (List.length cs)
~~~

### LoopLock.Sparse.packed_optimal

Also in / 其他分组　torus

~~~lean
@LoopLock.Sparse.packed_optimal : ∀ {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    let z := LoopLock.SAT.unpack (LoopLock.Sparse.pack cs);
    LoopLock.Optimal z.n z.position z.word ↔ ¬LoopLock.SAT.RawSat cs
~~~

### LoopLock.Sparse.packed_threshold

Also in / 其他分组　torus

~~~lean
@LoopLock.Sparse.packed_threshold : ∀ {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    let z := LoopLock.SAT.unpack (LoopLock.Sparse.pack cs);
    LoopLock.AtMost z.n z.position z.threshold ↔ LoopLock.SAT.RawSat cs
~~~

## loopdiam

### Rect.linear_diameter

Also in / 其他分组　size

~~~lean
@Rect.linear_diameter : ∀ {m n : Nat},
  2 ≤ m →
    2 ≤ n →
      ∃ d, Rect.Diameter m n d ∧ (∀ (k : Nat), Rect.Diameter m n k → k = d) ∧ 2 * (m * n) ≤ 3 * d ∧ d ≤ 1168 * (m * n)
~~~

### Rect.pair_diameter

Also in / 其他分组　size

~~~lean
@Rect.pair_diameter : ∀ {m n d : Nat}, Rect.Diameter m n d → Rect.PairDiameter m n d
~~~

## manhattan

### MDCalls.Script.parse_inj

~~~lean
@MDCalls.Script.parse_inj : ∀ {T C : Type} [inst : DecidableEq T] [inst_1 : DecidableEq C] (N : MDFlow.Net T C)
  {ws vs : MDVisit.Word},
  MDCalls.Script.ExactWord N ws →
    MDCalls.Script.ExactWord N vs → MDCalls.Script.parse N ws = MDCalls.Script.parse N vs → ws = vs
~~~

### MDCalls.Script.send_inj

~~~lean
@MDCalls.Script.send_inj : ∀ {T C : Type} [inst : DecidableEq T] [inst_1 : DecidableEq C] (N : MDFlow.Net T C)
  {ρ σ : T → Bool} {xs ys : List (MDFlow.Port T C)},
  MDFlow.Valid N ρ xs → MDFlow.Valid N σ ys → MDCalls.Script.send N ρ xs = MDCalls.Script.send N σ ys → ρ = σ ∧ xs = ys
~~~

### MDCalls.Script.send_ok

~~~lean
@MDCalls.Script.send_ok : ∀ {T C : Type} [inst : DecidableEq T] [inst_1 : DecidableEq C] (N : MDFlow.Net T C)
  {ρ : T → Bool} {xs : List (MDFlow.Port T C)},
  MDFlow.Valid N ρ xs →
    MDCalls.Script.Solves N (MDCalls.Script.send N ρ xs) ∧
      (List.length (MDCalls.Script.send N ρ xs) =
          MDVisit.amount (MDCalls.printing N) + if ρ N.guard = Bool.true then 2 else 0) ∧
        MDCalls.Script.parse N (MDCalls.Script.send N ρ xs) = ρ ∧
          MDCalls.Script.ticks N ρ xs ≤
            MDJoin.Tape.cost (MDCalls.Script.requests N) (List.length (MDCalls.Script.send N ρ xs))
~~~

### MDCalls.Script.send_parse

~~~lean
@MDCalls.Script.send_parse : ∀ {T C : Type} [inst : DecidableEq T] [inst_1 : DecidableEq C] (N : MDFlow.Net T C)
  {ws : MDVisit.Word},
  MDCalls.Script.ExactWord N ws →
    ∃ ys,
      MDFlow.Valid N (MDCalls.Script.parse N ws) ys ∧
        MDCalls.Script.parse N ws N.guard = Bool.false ∧ MDCalls.Script.send N (MDCalls.Script.parse N ws) ys = ws
~~~

### MDCalls.decision

~~~lean
@MDCalls.decision : ∀ {T C X : Type} {w : MDFlow.Wire T C} {s : MDScene.Split w X} {L : MDScene.Layout s}
  [inst : DecidableEq T] [inst_1 : DecidableEq C] [inst_2 : DecidableEq X] {guard : T}
  {mounts : MDCalls.Node T C X → MDVisit.Mount} (e : DirectedTRVB.Enum (MDCalls.Units T C X)) (r : MDScene.Ready L)
  (h : MDCalls.Installed L guard mounts),
  MDCalls.Root L →
    ((∃ k,
        k ≤ MDVisit.amount (MDJoin.shell (MDCalls.figure e r h).base) ∧
          OptimalSearch.Walk (Parking.RealEdge L.n) (MDJoin.board L.n (MDJoin.shell (MDCalls.figure e r h).base)) k
            (Belt.Reversed.rowGoal L.n)) ↔
      MDFlow.WidePossible s guard Bool.false)
~~~

### MDCalls.decode

~~~lean
@MDCalls.decode : ∀ {T C X : Type} [inst : DecidableEq T] {guard : T} {mounts : MDCalls.Node T C X → MDVisit.Mount}
  [inst_1 : DecidableEq C] [inst_2 : DecidableEq X] {w : MDFlow.Wire T C} {s : MDScene.Split w X} {L : MDScene.Layout s}
  {cs : MDCalls.Calls T C X},
  MDCalls.Installed L guard mounts →
    MDCalls.Run s.next Option.none cs →
      MDCalls.Matched cs →
        (∀ (g : MDCalls.Node T C X), MDVisit.Legal (MDCalls.mounted guard mounts g) (MDCalls.localWord L g cs)) →
          MDCalls.read guard cs guard = Bool.false ∧
            MDFlow.WideValid s (MDCalls.read guard cs) (List.map Prod.fst cs) ∧
              cs = MDCalls.build (MDCalls.read guard cs) (List.map Prod.fst cs)
~~~

### MDCalls.delivered

~~~lean
@MDCalls.delivered : ∀ {T C X : Type} {w : MDFlow.Wire T C} {s : MDScene.Split w X} {L : MDScene.Layout s}
  [inst : DecidableEq T] [inst_1 : DecidableEq C] [inst_2 : DecidableEq X] {ρ : T → Bool}
  {xs : List (MDFlow.Mark T C X)} {guard : T} {mounts : MDCalls.Node T C X → MDVisit.Mount}
  (e : DirectedTRVB.Enum (MDCalls.Units T C X)) (r : MDScene.Ready L) (h : MDCalls.Installed L guard mounts),
  MDFlow.WideValid s ρ xs →
    ∃ w_1 t,
      MDJoin.Trail (L.outp Option.none) w_1 (L.inp Option.none) ∧
        MDVisit.Play Bool.true (MDCalls.figure e r h).base w_1 t ∧
          MDVisit.Settled t ∧
            (List.length w_1 = MDVisit.amount (MDCalls.figure e r h).base + if ρ guard = Bool.true then 2 else 0) ∧
              ∀ (x y : MDVisit.Cell), (x, y) ∈ w_1 → ∃ i, MDJoin.ends ((MDCalls.figure e r h).part i) x y
~~~

### MDCalls.extracted

~~~lean
@MDCalls.extracted : ∀ {T C X : Type} {w : MDFlow.Wire T C} {s : MDScene.Split w X} {L : MDScene.Layout s}
  [inst : DecidableEq T] [inst_1 : DecidableEq C] [inst_2 : DecidableEq X] {guard : T}
  {mounts : MDCalls.Node T C X → MDVisit.Mount} (e : DirectedTRVB.Enum (MDCalls.Units T C X)) (r : MDScene.Ready L)
  (h : MDCalls.Installed L guard mounts) {v : MDVisit.Word} {t : MDVisit.Stock},
  MDJoin.Trail (L.outp Option.none) v (L.inp Option.none) →
    MDVisit.Play Bool.false (MDCalls.figure e r h).base v t → MDVisit.Settled t → MDFlow.WidePossible s guard Bool.false
~~~

### MDCalls.printing_score

~~~lean
@MDCalls.printing_score : ∀ {T C : Type} [inst : DecidableEq T] [inst_1 : DecidableEq C] (N : MDFlow.Net T C),
  Geo.score (MDGrid.layout N).n (MDJoin.board (MDGrid.layout N).n (MDCalls.printing N)) =
    17 * MDGrid.blocks N + 343 * N.taps.seq.length + 164 * N.clocks.seq.length + 78 +
      8 * (MDGrid.crossings N).seq.length
~~~

### MDCalls.routine

~~~lean
@MDCalls.routine : ∀ {T C X : Type} {w : MDFlow.Wire T C} {s : MDScene.Split w X} {L : MDScene.Layout s}
  [inst : DecidableEq T] [inst_1 : DecidableEq C] [inst_2 : DecidableEq X] {guard : T}
  {mounts : MDCalls.Node T C X → MDVisit.Mount} (e : DirectedTRVB.Enum (MDCalls.Units T C X)) (r : MDScene.Ready L)
  (h : MDCalls.Installed L guard mounts),
  MDCalls.Root L →
    ∀ {b : Bool},
      MDFlow.WidePossible s guard b →
        ∃ v t,
          MDJoin.Trail (0, 0) v (0, 0) ∧
            MDVisit.Play Bool.true (MDJoin.shell (MDCalls.figure e r h).base) v t ∧
              MDVisit.Settled t ∧
                List.length v =
                  MDVisit.amount (MDJoin.shell (MDCalls.figure e r h).base) + if b = Bool.true then 2 else 0
~~~

### MDFlow.Input.Grid.provision

~~~lean
MDFlow.Input.Grid.provision : ∀ (cs : MDFlow.Input.Raw),
  MDFlow.Input.Three cs →
    MDScene.Ready (MDFlow.Input.Grid.grid cs) ∧
      (MDFlow.Input.Grid.grid cs).n ≤ 3672 * List.length cs + 1755 ∧
        (MDFlow.WidePossible (MDFlow.Input.Grid.split cs) (MDFlow.Input.net cs).guard Bool.false ↔
            MDFlow.Input.Sat cs) ∧
          MDFlow.WideValid (MDFlow.Input.Grid.split cs) (MDFlow.Input.modes cs) (MDFlow.Input.Grid.rescue cs) ∧
            MDFlow.Input.modes cs (MDFlow.Input.net cs).guard = Bool.true ∧
              (MDFlow.Input.Grid.rescue cs).length + 1 = MDFlow.Input.width cs + 2 * MDFlow.Input.Grid.count cs ∧
                (MDFlow.Input.Grid.rescue cs).length + MDFlow.Input.width cs + 1 ≤
                    2 * (MDFlow.Input.width cs * MDFlow.Input.width cs) ∧
                  MDFlow.Input.width cs ≤ 74 * List.length cs + 34
~~~

### MDFlow.Input.Sharp.reduction

~~~lean
MDFlow.Input.Sharp.reduction : ∀ (cs : MDFlow.Input.Raw),
  MDFlow.Input.Three cs →
    MDFlow.Input.Sharp.side cs = 1088 * (List.join cs).length + 408 * List.length cs + 1755 ∧
      MDFlow.Input.Sharp.side cs ≤ 3672 * List.length cs + 1755 ∧
        OptimalSearch.Sliding.Hard.Filled (MDFlow.Input.Sharp.side cs) (MDFlow.Input.Sharp.start cs) ∧
          (MDFlow.Input.Sharp.start cs).snd = (↑(MDFlow.Input.Sharp.side cs), ↑(MDFlow.Input.Sharp.side cs)) ∧
            0 < MDFlow.Input.Sharp.budget cs ∧
              (∀ (i : Belt.Reversed.Number (MDFlow.Input.Sharp.side cs)),
                  Geo.weight (Belt.Reversed.rowGoal (MDFlow.Input.Sharp.side cs)) (MDFlow.Input.Sharp.start cs) i ≤ 2) ∧
                (∃ v,
                    MDJoin.Follows (MDFlow.Input.Sharp.side cs) (MDFlow.Input.Sharp.start cs) v
                        (Belt.Reversed.rowGoal (MDFlow.Input.Sharp.side cs)) ∧
                      List.length v = MDFlow.Input.Sharp.budget cs + 2) ∧
                  (MDFlow.Input.Sharp.feasible cs (MDFlow.Input.Sharp.budget cs) ↔ MDFlow.Input.Sat cs) ∧
                    (MDFlow.Input.Sharp.optimal cs (MDFlow.Input.Sharp.budget cs) ↔ MDFlow.Input.Sat cs) ∧
                      (MDFlow.Input.Sharp.optimal cs (MDFlow.Input.Sharp.budget cs + 2) ↔ ¬MDFlow.Input.Sat cs)
~~~

### MDFlow.Input.equivalent

~~~lean
@MDFlow.Input.equivalent : ∀ {cs : MDFlow.Input.Raw},
  MDFlow.Input.Three cs → (MDFlow.Possible (MDFlow.Input.net cs) Bool.false ↔ MDFlow.Input.Sat cs)
~~~

### MDGrid.area_ratio

~~~lean
@MDGrid.area_ratio : ∀ {T C : Type} [inst : DecidableEq T] [inst_1 : DecidableEq C] (N : MDFlow.Net T C),
  let n := (MDGrid.layout N).n;
  let M := Geo.score n (MDJoin.board n (MDCalls.printing N));
  25 * M ≤ n * n ∧ n * n ≤ 68 * M
~~~

### MDGrid.input_ratio

~~~lean
MDGrid.input_ratio : ∀ (cs : MDFlow.Input.Raw),
  let n := (MDGrid.layout (MDFlow.Input.net cs)).n;
  let M := Geo.score n (MDJoin.board n (MDCalls.printing (MDFlow.Input.net cs)));
  28 * M ≤ n * n ∧ n * n ≤ 56 * M
~~~

### MDGrid.raw_size

~~~lean
MDGrid.raw_size : ∀ (cs : MDFlow.Input.Raw),
  (MDGrid.layout (MDFlow.Input.net cs)).n = 1088 * (List.join cs).length + 408 * List.length cs + 1755
~~~

### MDGrid.ready

~~~lean
@MDGrid.ready : ∀ {T C : Type} [inst : DecidableEq T] [inst_1 : DecidableEq C] (N : MDFlow.Net T C),
  MDScene.Ready (MDGrid.layout N)
~~~

### MDJoin.BoardOK.decision

~~~lean
@MDJoin.BoardOK.decision : ∀ {n : Nat} {s : MDVisit.Stock},
  MDJoin.BoardOK n s →
    ((∃ k,
        k ≤ MDVisit.amount s ∧ OptimalSearch.Walk (Parking.RealEdge n) (MDJoin.board n s) k (Belt.Reversed.rowGoal n)) ↔
      ∃ w t, MDJoin.Trail (0, 0) w (0, 0) ∧ MDVisit.Play Bool.false s w t ∧ MDVisit.Settled t)
~~~

### MDJoin.BoardOK.word_iff

~~~lean
@MDJoin.BoardOK.word_iff : ∀ {n : Nat} {s : MDVisit.Stock},
  MDJoin.BoardOK n s →
    ∀ (w : MDVisit.Word),
      MDJoin.Follows n (MDJoin.board n s) w (Belt.Reversed.rowGoal n) ∧ List.length w = MDVisit.amount s ↔
        MDJoin.Trail (0, 0) w (0, 0) ∧ ∃ t, MDVisit.Play Bool.false s w t ∧ MDVisit.Settled t
~~~

### MDJoin.Dock.read

~~~lean
@MDJoin.Dock.read : ∀ {I : Type} {a b : MDVisit.Cell} {w : MDVisit.Word} {D : MDJoin.Dock I} [inst : DecidableEq I]
  {t : MDVisit.Stock},
  MDJoin.Trail a w b →
    MDVisit.Play Bool.false D.base w t →
      MDVisit.Settled t →
        D.exterior a →
          D.exterior b →
            ∃ l,
              MDJoin.Trail a (MDJoin.edges l) b ∧
                (∀ (i : I) (x y : MDVisit.Cell), (i, x, y) ∈ l → x ∈ (D.part i).ins ∧ y ∈ (D.part i).outs) ∧
                  ∀ (i : I), MDVisit.Legal (D.part i) (MDJoin.select i l)
~~~

### MDJoin.Dock.write

~~~lean
@MDJoin.Dock.write : ∀ {I : Type} {a b : MDVisit.Cell} {l : MDJoin.Log I} [inst : DecidableEq I] (D : MDJoin.Dock I),
  MDJoin.Trail a (MDJoin.edges l) b →
    ¬a ∈ List.map Prod.fst D.base →
      ∀ (paid : Bool) (u : I),
        (∀ (i : I),
            if paid = Bool.true ∧ i = u then MDVisit.Extra (D.part i) (MDJoin.select i l)
            else MDVisit.Legal (D.part i) (MDJoin.select i l)) →
          ∃ w t,
            MDJoin.Trail a w b ∧
              MDVisit.Play Bool.true D.base w t ∧
                MDVisit.Settled t ∧
                  (List.length w = MDVisit.amount D.base + if paid = Bool.true then 2 else 0) ∧
                    ∀ (x y : MDVisit.Cell), (x, y) ∈ w → ∃ i, MDJoin.ends (D.part i) x y
~~~

### MDJoin.road_legal

~~~lean
@MDJoin.road_legal : ∀ {a b : MDVisit.Cell} {mid : List MDVisit.Cell},
  MDScene.chain MDScene.adj a mid b →
    MDScene.Fresh (a :: mid ++ [b]) →
      ∀ (calls : MDVisit.Word), MDVisit.Legal (MDJoin.road a mid b) calls ↔ calls = [(a, b)]
~~~

### MDJoin.shell_elim

~~~lean
@MDJoin.shell_elim : ∀ {s : MDVisit.Stock},
  MDJoin.Shield s →
    ¬(1, 0) ∈ List.map Prod.fst s →
      (∃ w t, MDJoin.Trail (0, 0) w (0, 0) ∧ MDVisit.Play Bool.false (MDJoin.shell s) w t ∧ MDVisit.Settled t) →
        ∃ u v, MDJoin.Trail (1, 0) u (0, 1) ∧ MDVisit.Play Bool.false s u v ∧ MDVisit.Settled v
~~~

### MDJoin.shell_intro

~~~lean
@MDJoin.shell_intro : ∀ {s v : MDVisit.Stock} {u : MDVisit.Word},
  ¬(0, 0) ∈ List.map Prod.fst s →
    ¬(1, 0) ∈ List.map Prod.fst s →
      ¬(0, 1) ∈ List.map Prod.snd s →
        MDJoin.Trail (1, 0) u (0, 1) →
          MDVisit.Play Bool.true s u v →
            MDVisit.Settled v →
              MDJoin.Avoid u →
                MDJoin.Trail (0, 0) (MDJoin.surround u) (0, 0) ∧
                  MDVisit.Play Bool.true (MDJoin.shell s) (MDJoin.surround u) (MDJoin.finish v) ∧
                    MDVisit.Settled (MDJoin.finish v) ∧ List.length (MDJoin.surround u) = List.length u + 2
~~~

### MDPad.displayed

~~~lean
@MDPad.displayed : ∀ {n : Nat} {X : Belt.Reversed.Normal n},
  OptimalSearch.Walk (Parking.RealEdge n) X (Geo.score n X + 2) (Belt.Reversed.rowGoal n) →
    (OptimalSearch.Exact (Parking.RealEdge n) X (Belt.Reversed.rowGoal n) (Geo.score n X + 2) ↔
      ¬OptimalSearch.Walk (Parking.RealEdge n) X (Geo.score n X) (Belt.Reversed.rowGoal n))
~~~

### MDPad.gap

~~~lean
@MDPad.gap : ∀ {n : Nat} {X : Belt.Reversed.Normal n} (t : Nat),
  OptimalSearch.Sliding.Hard.Filled n X →
    X.snd = MDPad.corner n →
      0 < Geo.score n X →
        OptimalSearch.Walk (Parking.RealEdge n) X (Geo.score n X + 2) (Belt.Reversed.rowGoal n) →
          let D := MDPad.pad t X;
          let K := Geo.score (n + t) D + 2 * t;
          OptimalSearch.Walk (Parking.RealEdge (n + t)) D (K + 2) (Belt.Reversed.rowGoal (n + t)) ∧
            (OptimalSearch.Exact (Parking.RealEdge (n + t)) D (Belt.Reversed.rowGoal (n + t)) K ↔
                OptimalSearch.Walk (Parking.RealEdge n) X (Geo.score n X) (Belt.Reversed.rowGoal n)) ∧
              (OptimalSearch.Exact (Parking.RealEdge (n + t)) D (Belt.Reversed.rowGoal (n + t)) (K + 2) ↔
                ¬OptimalSearch.Walk (Parking.RealEdge n) X (Geo.score n X) (Belt.Reversed.rowGoal n))
~~~

### MDPad.linear_threshold

~~~lean
@MDPad.linear_threshold : ∀ {n a b : Nat} {X : Belt.Reversed.Normal n},
  a < 2 * b →
    OptimalSearch.Sliding.Hard.Filled n X →
      X.snd = MDPad.corner n →
        0 < Geo.score n X →
          let t := MDPad.width a b n;
          MDPad.Within (MDPad.pad t X) (a * (n + t) / b) ↔
            OptimalSearch.Walk (Parking.RealEdge n) X (Geo.score n X) (Belt.Reversed.rowGoal n)
~~~

### MDVisit.backup_iff

~~~lean
@MDVisit.backup_iff : ∀ {cs : MDVisit.Word}, MDVisit.Legal MDVisit.backup cs ↔ cs ∈ MDVisit.backupWords Bool.false
~~~

### MDVisit.clock_iff

~~~lean
@MDVisit.clock_iff : ∀ {cs : MDVisit.Word}, MDVisit.Legal MDVisit.clock cs ↔ cs = MDVisit.clockWord
~~~

### MDVisit.cross_iff

~~~lean
@MDVisit.cross_iff : ∀ {cs : MDVisit.Word}, MDVisit.Legal MDVisit.cross cs ↔ cs ∈ MDVisit.crossWords
~~~

### MDVisit.tap_iff

~~~lean
@MDVisit.tap_iff : ∀ {cs : MDVisit.Word}, MDVisit.Legal MDVisit.tap cs ↔ ∃ b, cs ∈ MDVisit.tapWords b
~~~

## mdarray

### MDBudget.Marker.basic

~~~lean
@MDBudget.Marker.basic : ∀ {I : Type} [inst : DecidableEq I] {q : Nat} (D : MDFlow.Boolean.Circuit I q)
  (ds : List MDJoin.Arrow.Dir),
  let N := MDBudget.PriorityBoard.box D.triple;
  (MDBudget.Marker.decode (MDBudget.Match.side N) D.inputs.seq Bool.false ds).val =
    Option.some
      (MDBudget.Marker.records D.inputs.seq (MDFlow.Boolean.Circuit.read (MDBudget.PriorityBoard.restore D.triple ds)))
~~~

### MDBudget.Marker.extra

~~~lean
@MDBudget.Marker.extra : ∀ {I : Type} [inst : DecidableEq I] {q : Nat} (D : MDFlow.Boolean.Circuit I q)
  (ds : List MDJoin.Arrow.Dir),
  let N := MDBudget.PriorityBoard.box (MDBudget.Extra.add D.triple);
  (MDBudget.Marker.decode (MDBudget.Match.side N) D.inputs.seq Bool.true ds).val =
    Option.map (MDBudget.Marker.records D.inputs.seq)
      (Option.map MDFlow.Boolean.Circuit.read (MDBudget.PriorityBoard.original D.triple ds))
~~~

### MDBudget.PriorityBoard.circuit_alternates

~~~lean
@MDBudget.PriorityBoard.circuit_alternates : ∀ {I : Type} [inst : DecidableEq I] {q : Nat}
  (D : MDFlow.Boolean.Circuit I q),
  D.Ordered →
    let N := MDBudget.PriorityBoard.box (MDBudget.Extra.add D.triple);
    (∀ (x : I → Bool),
        D.accepts x = Bool.true →
          (MDBudget.Match.shortest N (MDBudget.PriorityBoard.more D.triple (D.eval x)) ∧
              MDBudget.PriorityBoard.more D.triple (D.eval x) ≠ MDBudget.PriorityBoard.known D.triple) ∧
            Option.map MDFlow.Boolean.Circuit.read
                (MDBudget.PriorityBoard.original D.triple (MDBudget.PriorityBoard.more D.triple (D.eval x))) =
              Option.some x) ∧
      ∀ (ds : List MDJoin.Arrow.Dir),
        MDBudget.Match.shortest N ds →
          ds ≠ MDBudget.PriorityBoard.known D.triple →
            ∃ x,
              D.accepts x = Bool.true ∧
                Option.map MDFlow.Boolean.Circuit.read (MDBudget.PriorityBoard.original D.triple ds) = Option.some x ∧
                  MDBudget.PriorityBoard.more D.triple (D.eval x) = ds
~~~

### MDBudget.PriorityBoard.circuit_count

~~~lean
@MDBudget.PriorityBoard.circuit_count : ∀ {I : Type} [inst : DecidableEq I] {q : Nat} (D : MDFlow.Boolean.Circuit I q),
  D.Ordered →
    let N := MDBudget.PriorityBoard.box D.triple;
    MDFlow.Bip.Card (MDBudget.Match.strict N) D.number ∧
      MDJoin.Arrow.Manhattan (MDBudget.Match.side N) (MDBudget.Match.start N) = D.number ∧
        MDFlow.Bip.Card
          (fun v =>
            (MDBudget.Raster.guess (MDBudget.Match.side N)
                  (MDBudget.Output.entries (MDBudget.Match.side N) (MDBudget.Match.start N)) v).val =
              Bool.true)
          D.number
~~~

### MDBudget.PriorityBoard.circuit_gap

~~~lean
@MDBudget.PriorityBoard.circuit_gap : ∀ {I : Type} [inst : DecidableEq I] {q : Nat} (D : MDFlow.Boolean.Circuit I q),
  D.Ordered →
    let N := MDBudget.PriorityBoard.box D.triple;
    MDJoin.Arrow.Moves (MDBudget.Match.side N) (MDBudget.Match.start N) (MDBudget.PriorityBoard.spare D.triple)
        (Belt.Reversed.rowGoal (MDBudget.Match.side N)) ∧
      (MDBudget.PriorityBoard.spare D.triple).length = MDBudget.Match.M N + 2 ∧
        (MDBudget.Match.ground N ↔ ∃ x, D.accepts x = Bool.true) ∧
          (MDBudget.Match.shortest N (MDBudget.PriorityBoard.spare D.triple) ↔ ¬∃ x, D.accepts x = Bool.true)
~~~

### MDBudget.PriorityBoard.circuit_inverse

~~~lean
@MDBudget.PriorityBoard.circuit_inverse : ∀ {I : Type} [inst : DecidableEq I] {q : Nat}
  (D : MDFlow.Boolean.Circuit I q),
  D.Ordered →
    let N := MDBudget.PriorityBoard.box D.triple;
    (∀ (x : I → Bool),
        D.accepts x = Bool.true →
          MDBudget.Match.strict N (MDBudget.PriorityBoard.emit D.triple (D.eval x)) ∧
            MDFlow.Boolean.Circuit.read
                (MDBudget.PriorityBoard.restore D.triple (MDBudget.PriorityBoard.emit D.triple (D.eval x))) =
              x) ∧
      ∀ (ds : List MDJoin.Arrow.Dir),
        MDBudget.Match.strict N ds →
          D.accepts (MDFlow.Boolean.Circuit.read (MDBudget.PriorityBoard.restore D.triple ds)) = Bool.true ∧
            MDBudget.PriorityBoard.emit D.triple
                (D.eval (MDFlow.Boolean.Circuit.read (MDBudget.PriorityBoard.restore D.triple ds))) =
              ds
~~~

### MDBudget.PriorityBoard.circuit_more

~~~lean
@MDBudget.PriorityBoard.circuit_more : ∀ {I : Type} [inst : DecidableEq I] {q : Nat} (D : MDFlow.Boolean.Circuit I q),
  D.Ordered →
    let N := MDBudget.PriorityBoard.box (MDBudget.Extra.add D.triple);
    let ds := MDBudget.PriorityBoard.known D.triple;
    MDBudget.Match.shortest N ds ∧
      ((∃ w, MDBudget.Match.shortest N w ∧ w ≠ ds) ↔ ∃ z, D.accepts z = Bool.true) ∧
        MDFlow.Bip.Card (MDBudget.Match.shortest N) (D.number + 1) ∧
          MDJoin.Arrow.Manhattan (MDBudget.Match.side N) (MDBudget.Match.start N) = D.number + 1
~~~

### MDBudget.PriorityBoard.dimensions

~~~lean
@MDBudget.PriorityBoard.dimensions : ∀ {I : Type} [inst : DecidableEq I] {q : Nat} (D : MDFlow.Boolean.Circuit I q),
  MDBudget.Match.side (MDBudget.PriorityBoard.box D.triple) = 136 * (16 * D.inputs.seq.length + 37 * q + 8) + 123 ∧
    MDBudget.Match.side (MDBudget.PriorityBoard.box (MDBudget.Extra.add D.triple)) =
      136 * (23 * D.inputs.seq.length + 155 * q + 61) + 123
~~~

### MDBudget.PriorityBoard.other_strings

~~~lean
@MDBudget.PriorityBoard.other_strings : ∀ {I : Type} [inst : DecidableEq I] {q : Nat} (D : MDFlow.Boolean.Circuit I q),
  D.Ordered →
    let N := MDBudget.PriorityBoard.box (MDBudget.Extra.add D.triple);
    MDFlow.Bip.Card (fun ds => MDBudget.Match.shortest N ds ∧ ds ≠ MDBudget.PriorityBoard.known D.triple) D.number
~~~

## mdcount

### MDBudget.Answer.decode_ok

~~~lean
@MDBudget.Answer.decode_ok : ∀ {I J : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J] (F : MDFlow.Triple I J)
  (xs : List Bool),
  MDBudget.Binary.value xs = MDFlow.Bip.Source.oracle F →
    MDBudget.Binary.value (MDBudget.Answer.decode (MDBudget.FromTriple.encode F) xs).val =
        MDFlow.Bip.Source.satCount F ∧
      (MDBudget.Answer.decode (MDBudget.FromTriple.encode F) xs).time ≤ MDBudget.Answer.cap (MDFlow.Bip.Source.n F) ∧
        (MDBudget.Answer.decode (MDBudget.FromTriple.encode F) xs).val.length ≤ 2 * MDFlow.Bip.Source.n F + 1
~~~

### MDBudget.Answer.graph_bound

~~~lean
@MDBudget.Answer.graph_bound : ∀ {L R E : Type} [inst : DecidableEq L] [inst_1 : DecidableEq R]
  (G : MDFlow.Bip.Graph L R E), MDFlow.Bip.number G < 2 ^ MDBudget.Bipartite.v G
~~~

### MDBudget.Answer.oracle_bound

~~~lean
@MDBudget.Answer.oracle_bound : ∀ {I J : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J] (F : MDFlow.Triple I J),
  MDFlow.Bip.Source.oracle F < 2 ^ MDBudget.FromTriple.vertices (MDFlow.Bip.Source.n F) (MDFlow.Bip.Source.m F)
~~~

### MDBudget.Answer.postprocess

~~~lean
@MDBudget.Answer.postprocess : ∀ {I J : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J] (F : MDFlow.Triple I J),
  (MDBudget.Answer.tape F).length = MDBudget.FromTriple.vertices (MDFlow.Bip.Source.n F) (MDFlow.Bip.Source.m F) ∧
    MDBudget.Binary.value (MDBudget.Answer.tape F) = MDFlow.Bip.Source.oracle F ∧
      MDBudget.Binary.value (MDBudget.Answer.decode (MDBudget.FromTriple.encode F) (MDBudget.Answer.tape F)).val =
          MDFlow.Bip.Source.satCount F ∧
        (MDBudget.Answer.decode (MDBudget.FromTriple.encode F) (MDBudget.Answer.tape F)).time ≤
            MDBudget.Answer.cap (MDFlow.Bip.Source.n F) ∧
          (MDBudget.Answer.decode (MDBudget.FromTriple.encode F) (MDBudget.Answer.tape F)).val.length ≤
            2 * MDFlow.Bip.Source.n F + 1
~~~

### MDBudget.Bipartite.polynomial

~~~lean
@MDBudget.Bipartite.polynomial : ∀ {L R E : Type} [inst : DecidableEq L] [inst_1 : DecidableEq R]
  [inst_2 : DecidableEq E] (G : MDFlow.Bip.Graph L R E),
  (MDBudget.Bipartite.build (MDBudget.Bipartite.encode G)).time ≤
    MDBudget.Bipartite.cap (MDBudget.Bipartite.v G) (MDBudget.Bipartite.e G)
~~~

### MDBudget.FromTriple.polynomial

~~~lean
@MDBudget.FromTriple.polynomial : ∀ {I J : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J]
  (F : MDFlow.Triple I J),
  (MDBudget.FromTriple.build (MDBudget.FromTriple.encode F)).time ≤
    MDBudget.FromTriple.cap (MDFlow.Bip.Source.n F) (MDFlow.Bip.Source.m F)
~~~

### MDBudget.Input.correct

~~~lean
@MDBudget.Input.correct : ∀ {cs : MDFlow.Input.Raw},
  MDFlow.Input.Three cs →
    (MDBudget.Input.build cs).time ≤ MDBudget.Input.cap (List.length cs) ∧
      (MDBudget.Input.build cs).val.taps = (MDFlow.Input.net cs).taps.seq ∧
        (MDBudget.Input.build cs).val.clocks = (MDFlow.Input.net cs).clocks.seq ∧
          (MDBudget.Input.build cs).val.guard = (MDFlow.Input.net cs).guard ∧
            (∀ (p q : MDScene.Base (MDFlow.Input.T cs) (MDFlow.Input.C cs)),
                (p, q) ∈ (MDBudget.Input.build cs).val.wire ↔ (MDFlow.Input.net cs).wire p = q) ∧
              (∀ (t : MDFlow.Input.T cs) (b : Bool),
                  (t, b) ∈ (MDBudget.Input.build cs).val.modes ↔ MDFlow.Input.modes cs t = b) ∧
                (MDBudget.Input.build cs).val.trace = MDFlow.Input.trace cs
~~~

### MDBudget.Input.polynomial

~~~lean
@MDBudget.Input.polynomial : ∀ {cs : MDFlow.Input.Raw},
  MDFlow.Input.Three cs → (MDBudget.Input.build cs).time ≤ MDBudget.Input.cap (List.length cs)
~~~

### MDCalls.BIS.bijection

~~~lean
@MDCalls.BIS.bijection : ∀ {L R E : Type} [inst : DecidableEq L] [inst_1 : DecidableEq R] [inst_2 : DecidableEq E]
  (G : MDFlow.Bip.Graph L R E),
  (∀ (s : MDFlow.Bip.Set L R),
      MDFlow.Bip.IsSet G s →
        MDCalls.BIS.Shortest G (MDCalls.BIS.directions G s) ∧ MDCalls.BIS.chosen G (MDCalls.BIS.directions G s) = s) ∧
    ∀ (ds : List MDJoin.Arrow.Dir),
      MDCalls.BIS.Shortest G ds →
        MDFlow.Bip.IsSet G (MDCalls.BIS.chosen G ds) ∧ MDCalls.BIS.directions G (MDCalls.BIS.chosen G ds) = ds
~~~

### MDCalls.BIS.counted

~~~lean
@MDCalls.BIS.counted : ∀ {L R E : Type} [inst : DecidableEq L] [inst_1 : DecidableEq R] [inst_2 : DecidableEq E]
  (G : MDFlow.Bip.Graph L R E), MDJoin.Arrow.Manhattan (MDCalls.BIS.side G) (MDCalls.BIS.start G) = MDFlow.Bip.number G
~~~

### MDCalls.BIS.summary

~~~lean
@MDCalls.BIS.summary : ∀ {L R E : Type} [inst : DecidableEq L] [inst_1 : DecidableEq R] [inst_2 : DecidableEq E]
  (G : MDFlow.Bip.Graph L R E),
  let n := MDCalls.BIS.side G;
  let X := MDCalls.BIS.start G;
  let M := Geo.score n X;
  n = 136 * (G.left.seq.length + G.right.seq.length + 1 + G.edges.seq.length) + 123 ∧
    Belt.Solid n X ∧
      X.snd = (↑n, ↑n) ∧
        (∀ (i : Belt.Reversed.Number n), Geo.weight (Belt.Reversed.rowGoal n) X i ≤ 2) ∧
          25 * M ≤ n * n ∧
            n * n ≤ 68 * M ∧
              OptimalSearch.Exact (Parking.RealEdge n) X (Belt.Reversed.rowGoal n) M ∧
                MDCalls.BIS.Shortest G (MDCalls.BIS.directions G MDFlow.Bip.empty) ∧
                  MDFlow.Bip.Card (MDCalls.BIS.Shortest G) (MDFlow.Bip.number G) ∧
                    MDJoin.Arrow.Manhattan n X = MDFlow.Bip.number G
~~~

### MDCalls.BIS.verification

~~~lean
@MDCalls.BIS.verification : ∀ {L R E : Type} [inst : DecidableEq L] [inst_1 : DecidableEq R] [inst_2 : DecidableEq E]
  (G : MDFlow.Bip.Graph L R E) (ds : List MDJoin.Arrow.Dir),
  ds.length = MDCalls.BIS.length G →
    let r := MDJoin.Arrow.table (MDCalls.BIS.side G) (MDCalls.BIS.start G) ds (Geo.labels (MDCalls.BIS.side G));
    (r.out = Bool.true ↔ MDCalls.BIS.Shortest G ds) ∧
      r.time ≤
        2 * (MDCalls.BIS.side G * MDCalls.BIS.side G - 1) + 1 +
          (MDCalls.BIS.side G * MDCalls.BIS.side G - 1) * (2 * (MDCalls.BIS.side G * MDCalls.BIS.side G - 1) + 2)
~~~

### MDCalls.RouteBook.raw_signal

~~~lean
@MDCalls.RouteBook.raw_signal : ∀ {T C X : Type} {w : MDFlow.Wire T C} {s : MDScene.Split w X} {L : MDScene.Layout s}
  [inst : DecidableEq T] {guard : T} {mounts : MDCalls.Node T C X → MDVisit.Mount} [inst_1 : DecidableEq C]
  [inst_2 : DecidableEq X] {ρ : T → Bool} {xs : List (MDFlow.Mark T C X)},
  DirectedTRVB.Enum (MDCalls.Units T C X) →
    MDScene.Ready L →
      MDCalls.Installed L guard mounts →
        MDCalls.Root L →
          MDFlow.WideValid s ρ xs →
            ∀ (t : T), MDCalls.RouteBook.key mounts t ∈ MDCalls.RouteBook.print L guard mounts ρ xs ↔ ρ t = Bool.true
~~~

### MDCalls.Script.printing_time

~~~lean
@MDCalls.Script.printing_time : ∀ {T C : Type} [inst : DecidableEq T] [inst_1 : DecidableEq C] (N : MDFlow.Net T C)
  {ρ : T → Bool} {xs : List (MDFlow.Port T C)},
  MDFlow.Valid N ρ xs →
    let M := MDVisit.amount (MDCalls.printing N);
    MDCalls.Script.ticks N ρ xs ≤ (2 * M + 5) * M + M + 3
~~~

### MDFlow.Bip.Source.exact_words

~~~lean
@MDFlow.Bip.Source.exact_words : ∀ {I J : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J] (F : MDFlow.Triple I J),
  MDFlow.Bip.Card (MDCalls.BIS.Shortest (MDFlow.Bip.Source.graph F)) (MDFlow.Bip.Source.oracle F)
~~~

### MDFlow.Bip.Source.from_count

~~~lean
@MDFlow.Bip.Source.from_count : ∀ {I J : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J] (F : MDFlow.Triple I J)
  (z : Nat),
  MDFlow.Bip.Card (MDCalls.BIS.Shortest (MDFlow.Bip.Source.graph F)) z →
    MDFlow.Bip.Source.satCount F =
      z / 2 ^ ((2 * MDFlow.Bip.Source.n F + 1) * MDFlow.Bip.Source.n F) % 2 ^ (2 * MDFlow.Bip.Source.n F + 1)
~~~

### MDFlow.Bip.Source.side_formula

~~~lean
@MDFlow.Bip.Source.side_formula : ∀ {I J : Type} [inst : DecidableEq I] [inst_1 : DecidableEq J]
  (F : MDFlow.Triple I J), MDCalls.BIS.side (MDFlow.Bip.Source.graph F) = MDFlow.Bip.Source.order F
~~~

### MDGrid.Tables.report_score

~~~lean
MDGrid.Tables.report_score : ∀ (cs : MDFlow.Input.Raw),
  let N := MDFlow.Input.net cs;
  (MDGrid.Tables.report cs).snd.snd.snd.snd.snd.fst =
    Geo.score (MDGrid.layout N).n (MDJoin.board (MDGrid.layout N).n (MDCalls.printing N))
~~~

### MDJoin.Arrow.timed

~~~lean
@MDJoin.Arrow.timed : ∀ {n : Nat} {X : Belt.Reversed.Normal n},
  Belt.Solid n X →
    ∀ (ds : List MDJoin.Arrow.Dir),
      let r := MDJoin.Arrow.table n X ds (Geo.labels n);
      (r.out = Bool.true ↔ MDJoin.Arrow.Moves n X ds (Belt.Reversed.rowGoal n)) ∧
        r.time = ds.length + 1 + (n * n - 1) * (ds.length + 2)
~~~

### MDJoin.Arrow.verify_iff

~~~lean
@MDJoin.Arrow.verify_iff : ∀ {n : Nat} {X : Belt.Reversed.Normal n} {ds : List MDJoin.Arrow.Dir},
  Belt.Solid n X → (MDJoin.Arrow.verify n X ds = Bool.true ↔ MDJoin.Arrow.Moves n X ds (Belt.Reversed.rowGoal n))
~~~

## passage

### MDBudget.AnyBoard.band

~~~lean
MDBudget.AnyBoard.band : ∀ (n : Nat) (a : Array Nat) (x y : MDVisit.Cell) (v : List MDBudget.Weighted.Sym),
  (MDBudget.AnyBoard.trial n a x y v).time ≤ 26 * a.size + 13 * v.length + 31
~~~

### MDBudget.AnyBoard.genuine

~~~lean
@MDBudget.AnyBoard.genuine : ∀ {n : Nat} {a : Array Nat} {X : Belt.Reversed.Normal n},
  Belt.Solid n X →
    MDBudget.Raster.Packed n X a →
      ∀ (x y : MDVisit.Cell) (k : Nat) (b : Bool),
        MDFlow.Bip.Card
          (fun ds =>
            MDJoin.Arrow.Moves n X ds (Belt.Reversed.rowGoal n) ∧ ds.length = k ∧ MDBudget.AnyBoard.uses X x y ds = b)
          (MDBudget.AnyBoard.pick b (MDBudget.AnyBoard.score n a x y k))
~~~

### MDBudget.AnyBoard.unrestricted

~~~lean
@MDBudget.AnyBoard.unrestricted : ∀ {n : Nat} {a : Array Nat} {X : Belt.Reversed.Normal n},
  Belt.Solid n X →
    MDBudget.Raster.Packed n X a →
      ∀ (x y : MDVisit.Cell) (L : Nat),
        MDBudget.AnyBoard.enough X L →
          (MDBudget.Weighted.side L <
              MDBudget.Weighted.count L (MDBudget.Weighted.padded L (MDBudget.AnyBoard.test n a x y)) ↔
            ∃ k, MDBudget.AnyBoard.wins X x y k)
~~~

### MDBudget.AnyBoard.verify_length

~~~lean
@MDBudget.AnyBoard.verify_length : ∀ {n : Nat} {a : Array Nat} {X : Belt.Reversed.Normal n},
  Belt.Solid n X →
    MDBudget.Raster.Packed n X a →
      ∀ (x y : MDVisit.Cell) (L k : Nat),
        MDBudget.Weighted.side L <
            MDBudget.Weighted.count L
              (MDBudget.Weighted.focus k (MDBudget.Weighted.padded L (MDBudget.AnyBoard.test n a x y))) ↔
          k ≤ L ∧ MDBudget.AnyBoard.wins X x y k
~~~

### MDBudget.Ballot.complete

~~~lean
@MDBudget.Ballot.complete : ∀ {I : Type} [inst : DecidableEq I] {q : Nat} (D : MDFlow.Boolean.Circuit I q),
  D.Ordered →
    ∀ (ds : List MDJoin.Arrow.Dir),
      MDBudget.Match.shortest (MDBudget.PriorityBoard.box (MDBudget.Ballot.form D)) ds →
        MDBudget.PriorityBoard.emit (MDBudget.Ballot.form D)
            (MDBudget.Ballot.record D
              (MDBudget.Ballot.read (MDBudget.PriorityBoard.restore (MDBudget.Ballot.form D) ds))) =
          ds
~~~

### MDBudget.Ballot.correspondence

~~~lean
@MDBudget.Ballot.correspondence : ∀ {I : Type} [inst : DecidableEq I] {q : Nat} (D : MDFlow.Boolean.Circuit I q),
  D.Ordered →
    ∀ (x : I → Bool),
      let ds := MDBudget.PriorityBoard.emit (MDBudget.Ballot.form D) (MDBudget.Ballot.record D x);
      MDBudget.Match.shortest (MDBudget.PriorityBoard.box (MDBudget.Ballot.form D)) ds ∧
        MDBudget.Ballot.read (MDBudget.PriorityBoard.restore (MDBudget.Ballot.form D) ds) = x
~~~

### MDBudget.Ballot.delivered

~~~lean
@MDBudget.Ballot.delivered : ∀ {I : Type} [inst : DecidableEq I] {q : Nat} (D : MDFlow.Boolean.Circuit I q)
  (h : D.Ordered),
  let z := MDBudget.Ballot.report (MDBudget.FromCircuit.encode D) ⋯;
  let p := z.val;
  p.n = MDBudget.Ballot.span D.inputs.seq.length q ∧
    p.cells.size = p.n * p.n ∧
      z.time ≤ MDBudget.Ballot.expense D.inputs.seq.length q ∧
        (MDBudget.Raster.check p.n p.cells Option.none p.steps).val = Bool.true ∧
          MDFlow.Bip.Card (fun v => (MDBudget.Raster.accept p.n p.cells Option.none v).val = Bool.true)
              (2 ^ D.inputs.seq.length) ∧
            MDFlow.Bip.Card (fun v => (MDBudget.Passage.accepts p.n p.cells Bool.true v).val = Bool.true) D.number
~~~

### MDBudget.Ballot.majority

~~~lean
@MDBudget.Ballot.majority : ∀ {I : Type} [inst : DecidableEq I] {q : Nat} (D : MDFlow.Boolean.Circuit I q),
  D.Ordered → (MDBudget.Ballot.more D ↔ 2 ^ D.inputs.seq.length < 2 * D.number)
~~~

### MDBudget.Ballot.truth

~~~lean
@MDBudget.Ballot.truth : ∀ {I : Type} [inst : DecidableEq I] {q : Nat} (D : MDFlow.Boolean.Circuit I q),
  D.Ordered →
    ∀ (ds : List MDJoin.Arrow.Dir),
      MDBudget.Match.shortest (MDBudget.PriorityBoard.box (MDBudget.Ballot.form D)) ds →
        ∀ (b : Bool),
          MDBudget.Passage.uses (MDBudget.Match.side (MDBudget.PriorityBoard.box (MDBudget.Ballot.form D))) b ds ↔
            D.accepts (MDBudget.Ballot.read (MDBudget.PriorityBoard.restore (MDBudget.Ballot.form D) ds)) = b
~~~

### MDBudget.Digits.bounded

~~~lean
MDBudget.Digits.bounded : ∀ (L : Nat) (xs : List MDBudget.Digits.Tally),
  (∀ (z : MDBudget.Digits.Tally), z ∈ xs → z.fst + z.snd ≤ 4 ^ L) →
    let B := 4 ^ L + 1;
    MDBudget.Digits.value (B * B) (MDBudget.Digits.right B) xs <
        MDBudget.Digits.value (B * B) (MDBudget.Digits.left B) xs ↔
      MDBudget.Digits.first xs
~~~

### MDBudget.Passage.read_mode

~~~lean
@MDBudget.Passage.read_mode : ∀ {T C : Type} [inst : DecidableEq T] [inst_1 : DecidableEq C] (N : MDFlow.Net T C)
  (t : T),
  t ≠ N.guard →
    MDGrid.tapIndex N t = 2 →
      ∀ (b : Bool) (ds : List MDJoin.Arrow.Dir),
        MDBudget.Match.strict N ds →
          (MDBudget.Passage.uses (MDBudget.Match.side N) b ds ↔ MDBudget.Match.modes N ds t = b)
~~~

### MDBudget.Weighted.capacity

~~~lean
MDBudget.Weighted.capacity : ∀ (L : Nat),
  MDBudget.Weighted.radix L ^ (L + 1) ≤ MDBudget.Weighted.width L ∧
    MDBudget.Weighted.base L + 1 ≤ MDBudget.Weighted.radix L ∧ 0 < MDBudget.Weighted.radix L
~~~

### MDBudget.Weighted.earliest

~~~lean
MDBudget.Weighted.earliest : ∀ (g : Nat → MDBudget.Digits.Tally) (l : Nat),
  MDBudget.Digits.first (List.map g (MDBudget.Weighted.indices l)) ↔ ∃ j, j < l ∧ MDBudget.Weighted.atIndex g j
~~~

### MDBudget.Weighted.tested

~~~lean
MDBudget.Weighted.tested : ∀ (L k : Nat) (g : MDBudget.Weighted.Check),
  MDBudget.Weighted.side L < MDBudget.Weighted.count L (MDBudget.Weighted.focus k (MDBudget.Weighted.padded L g)) ↔
    MDBudget.Digits.first (MDBudget.Weighted.actual L g) ∧
      MDBudget.Weighted.seen (MDBudget.Weighted.actual L g) = Option.some k
~~~

### MDBudget.Weighted.votes_ok

~~~lean
MDBudget.Weighted.votes_ok : ∀ (L : Nat) (g : MDBudget.Weighted.Check),
  MDBudget.Weighted.side L < MDBudget.Weighted.count L (MDBudget.Weighted.padded L g) ↔
    MDBudget.Digits.first (MDBudget.Weighted.actual L g)
~~~

### MDFlow.Boolean.Twin.both

~~~lean
@MDFlow.Boolean.Twin.both : ∀ {I : Type} {q : Nat} (D : MDFlow.Boolean.Circuit I q),
  D.Ordered →
    ∀ (b : Bool),
      (MDFlow.Boolean.Twin.select D).accepts (MDFlow.Boolean.Twin.input Bool.false b fun x => Bool.false) = b
~~~

### MDFlow.Boolean.Twin.margin

~~~lean
@MDFlow.Boolean.Twin.margin : ∀ {I : Type} {q : Nat} [inst : DecidableEq I] (D : MDFlow.Boolean.Circuit I q),
  D.Ordered →
    let M := (MDFlow.Boolean.Twin.select D).number;
    let T := 2 ^ (MDFlow.Boolean.Twin.select D).inputs.seq.length;
    4 * M ≥ T ∧ 4 * M ≤ 3 * T ∧ (T < 2 * M ↔ 2 ^ D.inputs.seq.length < 2 * D.number)
~~~

### MDFlow.Boolean.Twin.ordered

~~~lean
@MDFlow.Boolean.Twin.ordered : ∀ {I : Type} {q : Nat} (D : MDFlow.Boolean.Circuit I q),
  D.Ordered → (MDFlow.Boolean.Twin.select D).Ordered
~~~

### MDFlow.Boolean.Twin.tally

~~~lean
@MDFlow.Boolean.Twin.tally : ∀ {I : Type} {q : Nat} [inst : DecidableEq I] (D : MDFlow.Boolean.Circuit I q),
  D.Ordered → (MDFlow.Boolean.Twin.select D).number = 2 ^ D.inputs.seq.length + 2 * D.number
~~~

## pattern

### Geo.PDB.complete

~~~lean
@Geo.PDB.complete : ∀ {n : Nat},
  512 ≤ n →
    let q := n / 256;
    let k := Geo.Comb.slots n q;
    let m := Geo.Comb.capacity n q;
    2 ^ Geo.inputBits n ≤ Geo.multiplicity q ^ 6193152 ∧
      n * n ≤ 35 * k ∧
        k ≤ m ∧
          ∃ S p,
            (Belt.Reversed.rowGoal n).fst p = Geo.Comb.corner n 0 0 ∧
              S.snd = (Geo.Nest.edge q, 3) ∧
                Geo.Family n m (Geo.multiplicity q) (Geo.depth q) S ∧
                  Geo.PDB.Slice n q k m S ∧
                    (n ^ 3 ≤ 384 ^ 3 * (Geo.score n S + 2) ∧ Geo.score n S + 2 ≤ 2 * n ^ 3) ∧
                      Geo.PDB.Bounds n q S ∧
                        Geo.Cut.Sharp n (Geo.Cut.wall n) p S ∧
                          Geo.Cut.Stops n S (Geo.score n S + 2) (Geo.Cut.sum n (Geo.Cut.wall n) p)
~~~

### Geo.Roster.additions

~~~lean
@Geo.Roster.additions : ∀ {n b : Nat} {gs : List (Geo.Drift.Offer n)}
  {B : OptimalSearch.Full (Belt.Reversed.Number n) → Nat},
  2 ≤ n →
    Geo.Drift.Usable gs b B →
      1 ≤ b →
        let js := Geo.Drift.rebuild (List.map Geo.Drift.normalize gs) B;
        List.map OptimalSearch.Group.labels js =
            List.map Geo.Drift.Offer.pattern gs ++ List.map (fun i => [i]) (Geo.labels n) ∧
          (∀ (j : OptimalSearch.Group (Belt.Reversed.Number n)),
              j ∈ js → j.labels.length ≤ b ∧ OptimalSearch.Distinct j.labels) ∧
            (∀ (a : OptimalSearch.Full (Belt.Reversed.Number n)),
                OptimalSearch.total (List.map (fun j => OptimalSearch.charge j a) js) = 2 * B a) ∧
              ∀ (x : Parking.Box (Belt.Reversed.Number n)) (d : Nat),
                OptimalSearch.Walk (Parking.RealEdge n) x d (Belt.Reversed.rowGoal n) →
                  2 * Geo.Wind.tot (Geo.Drift.signed x) gs ≤ ↑(OptimalSearch.total (List.map (Geo.Drift.bill x) js))
~~~

### Geo.Roster.necessary

~~~lean
@Geo.Roster.necessary : ∀ {n : Nat},
  3 ≤ n →
    let k := 2 * ((n - 1) / 2);
    let x := Geo.Roster.board n k;
    ∃ E,
      Geo.Roster.Ends k E ∧
        OptimalSearch.Sliding.Hard.Filled n x ∧
          (∃ d, OptimalSearch.Walk (Parking.RealEdge n) x d (Belt.Reversed.rowGoal n)) ∧
            Geo.score n x = k * (2 * (n - 1)) ∧
              (Geo.Drift.Usable (List.map (Geo.Roster.offer k) E) 1 fun x => k) ∧
                ↑(k * (Geo.score n x + 1)) ≤ Geo.Wind.tot (Geo.Drift.signed x) (List.map (Geo.Roster.offer k) E) ∧
                  ∀ (gs : List (Geo.Wind.GroupD n)) (W : List (Belt.Reversed.Number n)) (L : Nat),
                    0 < L →
                      Geo.Wind.Paid gs 1 L Geo.Wind.flat →
                        Geo.Roster.Uses gs E W → Geo.Roster.Catches n k L E gs → n * n + 3 ≤ W.length + 35 * n
~~~

## relative

### Loom.Route.near

~~~lean
@Loom.Route.near : ∀ {n : Nat},
  2 ^ 43 ≤ n →
    8 ∣ n →
      let r := n / 8192;
      let N := r ^ (r * r);
      0 < N ∧
        2 ^ Loom.Route.boardBits n ≤ N ^ 2 ^ 34 ∧
          2 ^ (Loom.Route.bits n * (n * n)) ≤ N ^ 2 ^ 34 ∧
            (∀ (w : Nat), 2 ^ w ≤ 2 * (n * n) → 2 ^ (w * (n * n)) ≤ N ^ 2 ^ 34) ∧
              ∃ S, S.snd = (↑n - 2, ↑n) ∧ Loom.Route.Hard n N S ∧ Loom.Route.Sharp n N S
~~~

### Loom.Route.paths

~~~lean
@Loom.Route.paths : ∀ {n : Nat},
  65536 ≤ n →
    8 ∣ n →
      ∃ S,
        S.snd = (3, 1) ∧
          ∃ out,
            (∀ (i j : Fin (Loom.Route.count (n / 8192))), out i = out j → i = j) ∧
              Belt.Reversed.Witness n (n / 8192) 1 Loom.Route.factor S out
~~~

### Loom.finish_load

~~~lean
@Loom.finish_load : ∀ {T : Type} {d : Belt.Data T} {r q : Nat} {a : Int} {x y : Parking.Box T},
  Loom.Scale d.L d.R r →
    Belt.Range d a q →
      ∀ (p p₀ : Loom.Pick r),
        Belt.Solid d.n x →
          x.snd = (a, 1) →
            Belt.Ready d a d.L d.R x →
              Belt.Solid d.n y →
                y.snd = (a, 1) →
                  (∀ (i : T), Loom.Zone a (x.fst i) → y.fst i = Loom.seal a d.L d.R p r (x.fst i)) →
                    (∀ (i : T), ¬Loom.Zone a (x.fst i) → ¬Loom.Zone a (y.fst i)) →
                      ∃ v,
                        Loom.PathCost d y v 0 (8 * d.n) ∧
                          v.snd = (a, 1) ∧
                            ∀ (i : T),
                              v.fst i =
                                if Loom.Zone a (x.fst i) then Loom.seal a d.L d.R p₀ (31 * r) (x.fst i) else y.fst i
~~~

### Loom.supply

~~~lean
@Loom.supply : {n : Nat} → 65536 ≤ n → Loom.Supply (Belt.tileset n (n / 8192)) (n / 8192)
~~~

## replays

### MDBudget.Answer.Examples.unit_decode

~~~lean
MDBudget.Answer.Examples.unit_decode : MDBudget.Binary.value
    (MDBudget.Answer.decode (MDBudget.FromTriple.encode MDFlow.Bip.Small.unitClause)
        (MDBudget.Binary.bits 21 262665)).val =
  1
~~~

### MDBudget.FromCircuit.Sample.bare_count

~~~lean
MDBudget.FromCircuit.Sample.bare_count : MDFlow.Bip.Source.satCount MDBudget.FromCircuit.Sample.bare.triple = 2
~~~

### MDBudget.FromCircuit.Sample.nand_count

~~~lean
MDBudget.FromCircuit.Sample.nand_count : MDFlow.Bip.Source.satCount MDBudget.FromCircuit.Sample.nand.triple = 3
~~~

### MDBudget.Input.cubic

~~~lean
@MDBudget.Input.cubic : ∀ {cs : MDFlow.Input.Raw},
  MDFlow.Input.Three cs →
    (MDBudget.Input.build cs).time ≤
      11740 * (List.length cs * (List.length cs * List.length cs)) + 28987 * (List.length cs * List.length cs) +
          20588 * List.length cs +
        4522
~~~

### MDFlow.Bip.Small.three

~~~lean
MDFlow.Bip.Small.three : MDFlow.Bip.number MDFlow.Bip.Small.edge = 3
~~~

### MDFlow.Bip.Small.weighted

~~~lean
MDFlow.Bip.Small.weighted : MDFlow.Bip.number (MDFlow.Bip.Source.graph MDFlow.Bip.Small.unitClause) = 262665
~~~

### MDFlow.Export.cable_eq

~~~lean
@MDFlow.Export.cable_eq : ∀ {T C : Type} [inst : DecidableEq T] [inst_1 : DecidableEq C] (N : MDFlow.Net T C)
  (e : MDGrid.Pin T C), MDFlow.Export.cable N (MDFlow.Export.entries N (MDGrid.crossings N).seq) e = MDGrid.cable N e
~~~

### MDFlow.Input.Examples.empty_clause

~~~lean
MDFlow.Input.Examples.empty_clause : ¬MDFlow.Possible (MDFlow.Input.net [[]]) Bool.false
~~~

### MDFlow.Input.Examples.empty_formula

~~~lean
MDFlow.Input.Examples.empty_formula : MDFlow.Possible (MDFlow.Input.net []) Bool.false
~~~

### MDFlow.Input.Examples.sizes

~~~lean
MDFlow.Input.Examples.sizes : MDFlow.Input.taps MDFlow.Input.Examples.sample = 51 ∧
  MDFlow.Input.clocks MDFlow.Input.Examples.sample = 18 ∧
    MDFlow.Input.width MDFlow.Input.Examples.sample = 190 ∧
      (MDFlow.Input.trace MDFlow.Input.Examples.sample).length = 189 ∧
        (MDFlow.Input.run MDFlow.Input.Examples.sample fun x => Bool.true).length = 189
~~~

### MDFlow.Input.Local.backward

~~~lean
MDFlow.Input.Local.backward : ∀ (cs : MDFlow.Input.Raw) {r : MDFlow.Input.Local.Transcript cs},
  MDFlow.Input.Local.Tight cs r → MDFlow.Input.Holds cs (MDFlow.Input.Local.extract cs r)
~~~

### MDFlow.Input.Local.compiled

~~~lean
MDFlow.Input.Local.compiled : ∀ (cs : MDFlow.Input.Raw),
  MDFlow.Input.Three cs →
    (MDFlow.Input.Grid.grid cs).n ≤ 3672 * List.length cs + 1755 ∧
      MDJoin.BoardOK (MDFlow.Input.Grid.grid cs).n (MDFlow.Input.Local.tiles cs) ∧
        (∀ (x a : MDVisit.Cell), (x, a) ∈ MDFlow.Input.Local.tiles cs → MDVisit.md x a ≤ 2) ∧
          ((∃ r, MDFlow.Input.Local.Tight cs r) ↔ MDFlow.Input.Sat cs) ∧
            MDFlow.Input.Local.Relaxed cs (MDFlow.Input.Local.fallback cs) ∧
              List.length (MDFlow.Input.Local.fallback cs) + 1 = MDFlow.Input.width cs + 2 * MDFlow.Input.Grid.count cs
~~~

### MDFlow.Input.Local.forward

~~~lean
MDFlow.Input.Local.forward : ∀ (cs : MDFlow.Input.Raw),
  MDFlow.Input.Three cs →
    ∀ {v : Int → Bool}, MDFlow.Input.Holds cs v → MDFlow.Input.Local.Tight cs (MDFlow.Input.Local.script cs v)
~~~

### MDFlow.Input.Local.reconstruct

~~~lean
MDFlow.Input.Local.reconstruct : ∀ (cs : MDFlow.Input.Raw),
  MDFlow.Input.Three cs →
    ∀ {v : Int → Bool},
      MDFlow.Input.Holds cs v →
        ∀ (x : Int), x ∈ MDFlow.Input.names cs → MDFlow.Input.Local.extract cs (MDFlow.Input.Local.script cs v) x = v x
~~~

## search

### Belt.all_semantics

~~~lean
@Belt.all_semantics : ∀ {n p b scale : Nat} {H : Belt.Puzzle n → Nat},
  OptimalSearch.Sliding.Hard.Size n p →
    0 < p →
      1 ≤ b ∧ 65536 * b ≤ n →
        0 < scale →
          OptimalSearch.Admissible (Parking.RealEdge n) H scale (OptimalSearch.Sliding.Hard.goal n p) →
            Belt.FitsBound n p b scale H →
              ∀ (next : Belt.Puzzle n → List (Belt.Puzzle n)),
                OptimalSearch.Enumerates (Parking.RealEdge n) next →
                  ∀ (prune : Bool),
                    OptimalSearch.EveryRun (Parking.RealEdge n) next H scale (OptimalSearch.Sliding.Hard.start n)
                        (OptimalSearch.Sliding.Hard.goal n p) prune (Belt.countBound n p) ∧
                      (∃ d,
                          OptimalSearch.Exact (Parking.RealEdge n) (OptimalSearch.Sliding.Hard.start n)
                            (OptimalSearch.Sliding.Hard.goal n p) d) ∧
                        ∀ (d : Nat),
                          OptimalSearch.Exact (Parking.RealEdge n) (OptimalSearch.Sliding.Hard.start n)
                              (OptimalSearch.Sliding.Hard.goal n p) d →
                            OptimalSearch.VerifyRuns next H scale (OptimalSearch.Sliding.Hard.start n)
                              (OptimalSearch.Sliding.Hard.goal n p) d prune (Belt.countBound n p)
~~~

### Belt.both_bound

~~~lean
@Belt.both_bound : ∀ {n p b scale D : Nat},
  OptimalSearch.Sliding.Hard.Size n p →
    0 < p →
      1 ≤ b ∧ 65536 * b ≤ n →
        ∀ {H : Belt.Puzzle n → Nat},
          0 < scale →
            Belt.FitsBound n p b scale H →
              OptimalSearch.Admissible (Parking.RealEdge n) H scale (OptimalSearch.Sliding.Hard.goal n p) →
                OptimalSearch.Walk (Parking.RealEdge n) (OptimalSearch.Sliding.Hard.start n) D
                    (OptimalSearch.Sliding.Hard.goal n p) →
                  ∀ (prune : Bool), Belt.Searches n p scale D H prune
~~~

### Belt.combined_hard

~~~lean
@Belt.combined_hard : ∀ {n p b scale : Nat},
  OptimalSearch.Sliding.Hard.Size n p →
    0 < p →
      2 ≤ b ∧ 65536 * b ≤ n →
        0 < scale →
          ∀ (family : Belt.Puzzle n → Bool → List (OptimalSearch.Group (OptimalSearch.Sliding.Hard.Tile n)))
            (unified : Belt.Puzzle n → List (OptimalSearch.Group (OptimalSearch.Sliding.Hard.Tile n))),
            (∀ (x : Belt.Puzzle n) (v : Bool), OptimalSearch.Sliding.AxisPrice (family x v) v b scale) →
              (∀ (x : Belt.Puzzle n), OptimalSearch.Allocated (unified x) b scale) →
                ∀ (next : Belt.Puzzle n → List (Belt.Puzzle n)),
                  OptimalSearch.Enumerates (Parking.RealEdge n) next →
                    ∀ (prune : Bool),
                      let H := Belt.combination n p scale family unified;
                      OptimalSearch.EveryRun (Parking.RealEdge n) next H scale (OptimalSearch.Sliding.Hard.start n)
                          (OptimalSearch.Sliding.Hard.goal n p) prune (Belt.countBound n p) ∧
                        (∃ d,
                            OptimalSearch.Exact (Parking.RealEdge n) (OptimalSearch.Sliding.Hard.start n)
                              (OptimalSearch.Sliding.Hard.goal n p) d) ∧
                          ∀ (d : Nat),
                            OptimalSearch.Exact (Parking.RealEdge n) (OptimalSearch.Sliding.Hard.start n)
                                (OptimalSearch.Sliding.Hard.goal n p) d →
                              OptimalSearch.VerifyRuns next H scale (OptimalSearch.Sliding.Hard.start n)
                                (OptimalSearch.Sliding.Hard.goal n p) d prune (Belt.countBound n p)
~~~

### Belt.explicit_verifiers

~~~lean
@Belt.explicit_verifiers : ∀ {n : Nat},
  65536 ≤ n →
    8 ∣ n →
      let p := n / 4096;
      let b := n / 65536;
      ∃ d,
        OptimalSearch.Exact (Parking.RealEdge n) (OptimalSearch.Sliding.Hard.start n)
            (OptimalSearch.Sliding.Hard.goal n p) d ∧
          ∀ (prune : Bool),
            OptimalSearch.VerifyRuns (OptimalSearch.Sliding.neighbors n (OptimalSearch.Sliding.Hard.labels n))
              (Belt.jointBound n p b) 1 (OptimalSearch.Sliding.Hard.start n) (OptimalSearch.Sliding.Hard.goal n p) d
              prune (Belt.countBound n p)
~~~

### Belt.exponential

~~~lean
@Belt.exponential : ∀ {n w : Nat},
  65536 ≤ n → 2 ^ w ≤ 2 * (n * n) → 2 ^ (w * (n * n)) ≤ Belt.countBound n (n / 4096) ^ (5 * (256 * 8192))
~~~

### Belt.hard_family

~~~lean
@Belt.hard_family : ∀ {n : Nat},
  65536 ≤ n →
    8 ∣ n →
      let p := n / 4096;
      let b := n / 65536;
      (ClearRows.Proper (↑n) (OptimalSearch.Sliding.Hard.goal n p).fst (OptimalSearch.Sliding.Hard.goal n p).snd ∧
          (OptimalSearch.Sliding.Hard.goal n p).snd = (↑n, ↑n) ∧
            ∀ (z : ClearRows.P),
              ClearRows.InBoard (↑n) z → z ≠ (↑n, ↑n) → ∃ i, (OptimalSearch.Sliding.Hard.goal n p).fst i = z) ∧
        (∀ (w : Nat), 2 ^ w ≤ 2 * (n * n) → 2 ^ (w * (n * n)) ≤ Belt.countBound n p ^ (5 * (256 * 8192))) ∧
          ∃ D,
            OptimalSearch.Walk (Parking.RealEdge n) (OptimalSearch.Sliding.Hard.start n) D
                (OptimalSearch.Sliding.Hard.goal n p) ∧
              ∀ (prune : Bool),
                Belt.Searches n p 1 D (Belt.jointBound n p b) prune ∧
                  (∀ (scale : Nat),
                      0 < scale →
                        ∀ (groups : Belt.Puzzle n → List (OptimalSearch.Group (OptimalSearch.Sliding.Hard.Tile n))),
                          (∀ (v : Belt.Puzzle n), OptimalSearch.Allocated (groups v) b scale) →
                            Belt.Searches n p scale D (Belt.library n p groups) prune) ∧
                    ∀ (scale : Nat),
                      0 < scale →
                        ∀ (H : Belt.Puzzle n → Nat),
                          OptimalSearch.Admissible (Parking.RealEdge n) H scale (OptimalSearch.Sliding.Hard.goal n p) →
                            Belt.FitsBound n p b scale H → Belt.Searches n p scale D H prune
~~~

### Belt.linear_inverse

~~~lean
@Belt.linear_inverse : ∀ {n p : Nat},
  OptimalSearch.Sliding.Hard.Size n p →
    0 < p →
      131072 ≤ n →
        ∀ (prune : Bool),
          let H := Belt.combination n p 1 (fun x x => []) fun x => [];
          OptimalSearch.EveryRun (Parking.RealEdge n)
              (OptimalSearch.Sliding.neighbors n (OptimalSearch.Sliding.Hard.labels n)) H 1
              (OptimalSearch.Sliding.Hard.start n) (OptimalSearch.Sliding.Hard.goal n p) prune (Belt.countBound n p) ∧
            (∃ d,
                OptimalSearch.Exact (Parking.RealEdge n) (OptimalSearch.Sliding.Hard.start n)
                  (OptimalSearch.Sliding.Hard.goal n p) d) ∧
              ∀ (d : Nat),
                OptimalSearch.Exact (Parking.RealEdge n) (OptimalSearch.Sliding.Hard.start n)
                    (OptimalSearch.Sliding.Hard.goal n p) d →
                  OptimalSearch.VerifyRuns (OptimalSearch.Sliding.neighbors n (OptimalSearch.Sliding.Hard.labels n)) H 1
                    (OptimalSearch.Sliding.Hard.start n) (OptimalSearch.Sliding.Hard.goal n p) d prune
                    (Belt.countBound n p)
~~~

### Belt.many

~~~lean
@Belt.many : ∀ {n p : Nat},
  OptimalSearch.Sliding.Hard.Size n p →
    ∀ (i j : Fin (Belt.fact (n / 64) ^ p)), Belt.last n p ↑i = Belt.last n p ↑j → i = j
~~~

### Belt.patterns

~~~lean
@Belt.patterns : ∀ {n p b scale D : Nat},
  OptimalSearch.Sliding.Hard.Size n p →
    0 < p →
      1 ≤ b ∧ 65536 * b ≤ n →
        0 < scale →
          ∀ (groups : Belt.Puzzle n → List (OptimalSearch.Group (OptimalSearch.Sliding.Hard.Tile n))),
            (∀ (v : Belt.Puzzle n), OptimalSearch.Allocated (groups v) b scale) →
              OptimalSearch.Walk (Parking.RealEdge n) (OptimalSearch.Sliding.Hard.start n) D
                  (OptimalSearch.Sliding.Hard.goal n p) →
                ∀ (prune : Bool), Belt.Searches n p scale D (Belt.library n p groups) prune
~~~

### Belt.ride_inj

~~~lean
@Belt.ride_inj : ∀ {T : Type} {d : Belt.Data T} {x : Parking.Box T} {a : Int} {q k t p : Nat},
  Belt.Stack d x a q p →
    Belt.Solid d.n x →
      x.snd = (a, 1) → k < Belt.fact q ^ p → t < Belt.fact q ^ p → Belt.ride d x a q p k = Belt.ride d x a q p t → k = t
~~~

### Belt.top

~~~lean
@Belt.top : ∀ {n p b D : Nat},
  OptimalSearch.Sliding.Hard.Size n p →
    0 < p →
      1 ≤ b ∧ 65536 * b ≤ n →
        OptimalSearch.Walk (Parking.RealEdge n) (OptimalSearch.Sliding.Hard.start n) D
            (OptimalSearch.Sliding.Hard.goal n p) →
          ∀ (prune : Bool), Belt.Searches n p 1 D (Belt.jointBound n p b) prune
~~~

## size

### CubicNoise.linear

~~~lean
CubicNoise.linear : ∀ (V : CubicNoise.Language),
  (∀ (n : Nat), n ^ 3 ≤ CubicNoise.table V n ∧ CubicNoise.table V n ≤ n ^ 3 + n ^ 2) ∧
    (∀ (i j : Nat), i < j → CubicNoise.table V i < CubicNoise.table V j) ∧
      (∀ (w : List Bool), ∃ x, CubicNoise.word w.length x = w) ∧
        ∀ (m : Nat),
          CubicNoise.Proper m (CubicNoise.sidePins m) ∧
            CubicNoise.Proper m (CubicNoise.budgetPins m) ∧
              (CubicNoise.sidePins m).length + (CubicNoise.budgetPins m).length + 1 = 16 * m + 19 ∧
                ∀ (x : CubicNoise.Stream),
                  2 ≤ CubicNoise.value x (CubicNoise.sidePins m) ∧
                    (CubicNoise.table V (CubicNoise.value x (CubicNoise.sidePins m)) ≤
                        CubicNoise.value x (CubicNoise.budgetPins m) ↔
                      V (CubicNoise.word m x) = Bool.true)
~~~

### LiteralLength.cubic_length

~~~lean
@LiteralLength.cubic_length : ∀ {A B : LiteralLength.Digits} {D : Int → Int} {m t : Nat} {neg : Bool},
  LiteralLength.Computes A B D neg m t →
    32 ≤ m → 2 * t ≤ m → m ≤ 2 * t + 2 → LiteralLength.Stable A B D m → m * m ≤ 1024 * (A.len + B.len)
~~~

### LiteralLength.gap_length

~~~lean
@LiteralLength.gap_length : ∀ {m t r : Nat} {A B : LiteralLength.Digits} {D : Int → Int} {neg : Bool},
  LiteralLength.Envelope D →
    LiteralLength.Computes A B D neg m t →
      LiteralLength.Canonical A m →
        LiteralLength.Margin A B D m r →
          0 < r → r * (r + 24) + 3 ≤ m → 32 ≤ m → 2 * t ≤ m → m ≤ 2 * t + 2 → m * m ≤ 1024 * (A.len + B.len)
~~~

### LiteralLength.product_length

~~~lean
@LiteralLength.product_length : ∀ {A B : LiteralLength.Digits} {m t : Nat} {neg : Bool} (e : Int),
  LiteralLength.Computes A B (fun x => e * x) neg m t →
    32 ≤ m → 2 * t ≤ m → m ≤ 2 * t + 2 → m * m ≤ 1024 * (A.len + B.len)
~~~

### LiteralLength.projection_bound

~~~lean
@LiteralLength.projection_bound : ∀ {A B : LiteralLength.Digits} {D : Int → Int} {m t b : Nat} {neg : Bool},
  LiteralLength.Computes A B D neg m t →
    1 ≤ t →
      t + 2 ≤ m →
        (LiteralLength.program A B D neg m).Pieces m b →
          let q := LiteralLength.activeCount A.line A.len m;
          m ≤ q + 2 ∧
            q ≤ A.len ∧
              ∀ (r : Nat),
                2 ≤ r → r ≤ q → LiteralLength.choose (q - r) (t - 1) < 2 * b ∨ (r - 5) * (r - 4) ≤ 64 * (A.len + B.len)
~~~

### QueryPacking.Forced.limit

~~~lean
@QueryPacking.Forced.limit : ∀ {C V h P L : Nat}, QueryPacking.Forced V C h P → C ≤ V → P ≤ 2 ^ L → C ≤ h + L
~~~

### QueryPacking.count_layer

~~~lean
@QueryPacking.count_layer : ∀ {m b u H A : Nat} {rs : List QueryPacking.Record},
  0 < b →
    rs.length = 2 ^ m →
      QueryPacking.Certified m b H A rs →
        u < m → QueryPacking.pop (QueryPacking.cutoff m b u) rs ≤ (3 * H + A + 2 + u) * 2 ^ (m - u)
~~~

### QueryPacking.exclude_poly

~~~lean
QueryPacking.exclude_poly : ∀ (H A c d m0 : Nat),
  ¬∀ (m : Nat),
      m0 < m →
        ∃ b rs,
          0 < b ∧
            b ≤ m ∧
              rs.length = 2 ^ m ∧
                QueryPacking.Certified m b H A rs ∧ ∀ (r : QueryPacking.Record), r ∈ rs → r.side ≤ 2 ^ c * m ^ d
~~~

### QueryPacking.majority_large

~~~lean
@QueryPacking.majority_large : ∀ {m b H A : Nat} {rs : List QueryPacking.Record},
  0 < b →
    rs.length = 2 ^ m →
      QueryPacking.Certified m b H A rs →
        QueryPacking.guardBits H A < m →
          2 * QueryPacking.pop (QueryPacking.cutoff m b (QueryPacking.guardBits H A)) rs < rs.length
~~~

### QueryPacking.mean_length

~~~lean
@QueryPacking.mean_length : ∀ {m b H A a s : Nat} {rs : List QueryPacking.Record},
  0 < b →
    rs.length = 2 ^ m →
      QueryPacking.Certified m b H A rs →
        (∀ (r : QueryPacking.Record), r ∈ rs → QueryPacking.Valid a s r) →
          (a + 1) * m * 2 ^ m ≤
            QueryPacking.sumOver QueryPacking.Record.longest rs +
              ((a + 1) * SizeGate.width b + QueryPacking.slack H A a s) * 2 ^ m
~~~

### QueryPacking.one_query

~~~lean
@QueryPacking.one_query : ∀ {α : Type} (rows : List QueryPacking.Row) (post : List (List Bool) → α) (V h w : Nat),
  QueryPacking.queryCount rows ≤ V →
    V ≤ w + h + 1 →
      (∀ (z : Nat),
          z < 2 ^ w →
            post (QueryPacking.unpack (List.map QueryPacking.Row.queries rows) z) ≠ post (QueryPacking.truth rows)) →
        V ≤ rows.length + 3 * h + 2
~~~

### SizeGate.Diagonal.Grid.growth_sharp

~~~lean
@SizeGate.Diagonal.Grid.growth_sharp : ∀ {a s t : Nat} (F : SizeGate.Diagonal.Family),
  2 ≤ a →
    1 ≤ s + t →
      ∃ D,
        SizeGate.Lower D a s ∧
          SizeGate.Upper D a t ∧
            (∀ (m : Nat),
                ∃ v,
                  List.length v = SizeGate.adviceLen a s t m ∧
                    SizeGate.Diagonal.Accurate D (SizeGate.readAdvice a s t) m v) ∧
              ∀ (i b : Nat),
                ∃ m,
                  b < m ∧
                    ∀ (v : Threshold.Bits),
                      SizeGate.Diagonal.Accurate D (F i) m v →
                        (s + t + 1) * a * SizeGate.width m ≤ List.length v + SizeGate.Diagonal.Grid.offsetPrice a s t
~~~

### SizeGate.Diagonal.binary_barrier

~~~lean
@SizeGate.Diagonal.binary_barrier : ∀ {a : Nat} (L : Threshold.Bits → Prop),
  2 ≤ a →
    ∃ D,
      (∀ (n : Nat), n ^ a ≤ D n ∧ D n ≤ n ^ a + 1) ∧
        (∀ (n : Nat), D n < D (n + 1)) ∧
          (∀ (n : Nat), SizeGate.Diagonal.delta D n ≤ SizeGate.Diagonal.delta D (n + 1)) ∧
            (∀ (n : Nat),
                SizeGate.Diagonal.stepPow a n ≤ SizeGate.Diagonal.delta D n + 1 ∧
                  SizeGate.Diagonal.delta D n ≤ SizeGate.Diagonal.stepPow a n + 1) ∧
              ∀ (x : Threshold.Bits),
                (L x ↔ SizeGate.Gate (SizeGate.threshold D) SizeGate.Mode.binary (SizeGate.wrapQuery a x)) ∧
                  List.length (SizeGate.wrapQuery a x) ≤ (a + 1) * (List.length x + 2) + 1
~~~

### SizeGate.Diagonal.hidden_convex

~~~lean
@SizeGate.Diagonal.hidden_convex : ∀ {a : Nat} (L : Threshold.Bits → Prop),
  2 ≤ a →
    ∀ (n : Nat), SizeGate.Diagonal.delta (SizeGate.hidden L a) n ≤ SizeGate.Diagonal.delta (SizeGate.hidden L a) (n + 1)
~~~

### SizeGate.Diagonal.sharp

~~~lean
@SizeGate.Diagonal.sharp : ∀ {a : Nat} (F : SizeGate.Diagonal.Family),
  2 ≤ a →
    ∃ D,
      SizeGate.Lower D a a ∧
        SizeGate.Upper D a (a + 3) ∧
          (∀ (n : Nat), D n < D (n + 1)) ∧
            (∀ (n : Nat), SizeGate.Diagonal.delta D n ≤ SizeGate.Diagonal.delta D (n + 1)) ∧
              (∀ (n : Nat),
                  0 < n →
                    11 * n ^ (a - 1) ≤ 2 ^ (a - 1) * SizeGate.Diagonal.delta D n ∧
                      SizeGate.Diagonal.delta D n ≤ 5 * 2 ^ a * n ^ (a - 1)) ∧
                (∀ (m : Nat),
                    ∃ v,
                      List.length v = a + 3 + a * SizeGate.width m + 1 ∧
                        SizeGate.Diagonal.Accurate D SizeGate.Diagonal.compareOne m v) ∧
                  ∀ (i b : Nat),
                    ∃ m,
                      b < m ∧
                        ∀ (v : Threshold.Bits),
                          SizeGate.Diagonal.Accurate D (F i) m v → a * (SizeGate.width m - a - 5) ≤ List.length v
~~~

### SizeGate.answer

~~~lean
@SizeGate.answer : ∀ {a s t : Nat} {D : Nat → Nat},
  SizeGate.Lower D a s →
    SizeGate.Upper D a t →
      ∀ (m : Nat),
        ∃ v,
          List.length v = SizeGate.adviceLen a s t m ∧
            ∀ (z : SizeGate.Tape),
              List.length z = m →
                (SizeGate.readAdvice a s t v z = Bool.true ↔ SizeGate.Gate (SizeGate.threshold D) SizeGate.Mode.unary z)
~~~

### SizeGate.either_unary

~~~lean
@SizeGate.either_unary : ∀ {F : SizeGate.Ask} {p : SizeGate.Poly},
  SizeGate.Reduces (SizeGate.threshold SizeGate.slider) SizeGate.Mode.unary F ∨
      SizeGate.Reduces (SizeGate.threshold SizeGate.loopover) SizeGate.Mode.unary F →
    SizeGate.Bounded p F →
      ∀ (C : SizeGate.Circuit),
        SizeGate.Correct C (SizeGate.uniAlgorithm F p C).fst ∧
          (SizeGate.uniAlgorithm F p C).snd ≤ SizeGate.Poly.eval (SizeGate.size C) (SizeGate.fullClock p)
~~~

### SizeGate.loop_adaptive

~~~lean
@SizeGate.loop_adaptive : ∀ {G : SizeGate.Adaptive.Generator} {q t : SizeGate.Poly} {c : Nat},
  SizeGate.Adaptive.Reduction SizeGate.loopover G q t c →
    ∀ (C : SizeGate.Circuit),
      SizeGate.Correct C (SizeGate.Adaptive.timed G SizeGate.loopPoly q t c C).fst ∧
        (SizeGate.Adaptive.timed G SizeGate.loopPoly q t c C).snd ≤
          SizeGate.Poly.eval (SizeGate.size C) (SizeGate.Adaptive.boundPoly SizeGate.loopPoly q t c)
~~~

### SizeGate.loop_binary

~~~lean
@SizeGate.loop_binary : ∀ {C : SizeGate.Circuit} {F : SizeGate.Ask} {L H A b : Nat},
  SizeGate.Reduces (SizeGate.threshold SizeGate.loopover) SizeGate.Mode.binary F →
    SizeGate.lengthBound C F L →
      SizeGate.RowsBound C F H →
        SizeGate.variableBound C F A b 1 →
          let solver := SizeGate.variableAlgorithm C F L A b 1 2 1;
          SizeGate.Correct C solver.fst ∧
            solver.snd ≤
              SizeGate.traceBound C.vars H (A * C.vars + b + 1 + 2 + 1) (2 ^ ((A * C.vars + (b + 6)) / (A + 3)))
~~~

### SizeGate.loopover_advice

~~~lean
SizeGate.loopover_advice : ∀ (m : Nat),
  ∃ v,
    List.length v ≤ 182 * SizeGate.width m ∧
      ∀ (z : SizeGate.Tape),
        List.length z = m →
          (SizeGate.readAdvice 2 1 11 v z = Bool.true ↔
            SizeGate.Gate (SizeGate.threshold SizeGate.loopover) SizeGate.Mode.unary z)
~~~

### SizeGate.loopover_gate

~~~lean
SizeGate.loopover_gate : ∀ (z : SizeGate.Tape) (u : SizeGate.Mode),
  SizeGate.Gate (SizeGate.threshold SizeGate.loopover) u z ↔
    ∃ n k, 2 ≤ n ∧ z = SizeGate.encode u n k ∧ ∀ (p : Rect.Board n n), Rect.Reachable p → Rect.Short k p
~~~

### SizeGate.slide_adaptive

~~~lean
@SizeGate.slide_adaptive : ∀ {G : SizeGate.Adaptive.Generator} {q t : SizeGate.Poly} {c : Nat},
  SizeGate.Adaptive.Reduction SizeGate.slider G q t c →
    ∀ (C : SizeGate.Circuit),
      SizeGate.Correct C (SizeGate.Adaptive.timed G SizeGate.slidePoly q t c C).fst ∧
        (SizeGate.Adaptive.timed G SizeGate.slidePoly q t c C).snd ≤
          SizeGate.Poly.eval (SizeGate.size C) (SizeGate.Adaptive.boundPoly SizeGate.slidePoly q t c)
~~~

### SizeGate.slide_binary

~~~lean
@SizeGate.slide_binary : ∀ {C : SizeGate.Circuit} {F : SizeGate.Ask} {L H A b : Nat},
  SizeGate.Reduces (SizeGate.threshold SizeGate.slider) SizeGate.Mode.binary F →
    SizeGate.lengthBound C F L →
      SizeGate.RowsBound C F H →
        SizeGate.variableBound C F A b 1 →
          let solver := SizeGate.variableAlgorithm C F L A b 1 3 9;
          SizeGate.Correct C solver.fst ∧
            solver.snd ≤
              SizeGate.traceBound C.vars H (A * C.vars + b + 9 + 3 + 1) (2 ^ ((A * C.vars + (b + 16)) / (A + 4)))
~~~

### SizeGate.slider_advice

~~~lean
SizeGate.slider_advice : ∀ (m : Nat),
  ∃ v,
    List.length v ≤ 5032 * SizeGate.width m ∧
      ∀ (z : SizeGate.Tape),
        List.length z = m →
          (SizeGate.readAdvice 3 9 64 v z = Bool.true ↔
            SizeGate.Gate (SizeGate.threshold SizeGate.slider) SizeGate.Mode.unary z)
~~~

### SizeGate.slider_gate

~~~lean
SizeGate.slider_gate : ∀ (z : SizeGate.Tape) (u : SizeGate.Mode),
  SizeGate.Gate (SizeGate.threshold SizeGate.slider) u z ↔
    ∃ n k,
      2 ≤ n ∧
        z = SizeGate.encode u n k ∧
          ∀ (A : SlideCore.Board) (a : SlideCore.Cell),
            SlideCore.Solvable n A a → SlideCore.Run n A id a (SlideCore.corner n) k
~~~

### SlideCore.cubic

~~~lean
@SlideCore.cubic : ∀ {n : Nat},
  2 ≤ n →
    ∃ d, SlideCore.MaxGoal n d ∧ (∀ (k : Nat), SlideCore.MaxGoal n k → k = d) ∧ n ^ 3 ≤ 2 ^ 9 * d ∧ d ≤ 2 ^ 64 * n ^ 3
~~~

### WeightProjection.exact_projection

~~~lean
@WeightProjection.exact_projection : ∀ {m r t : Nat} {D : Nat → Nat},
  WeightProjection.DistanceBounds D →
    t < m →
      1 ≤ r →
        WeightProjection.Projected m (4 * WeightProjection.top m r + 3) (WeightProjection.query m r t) ∧
          ∀ (x : WeightProjection.Bits),
            WeightProjection.Binary m x →
              WeightProjection.GapGate D r (WeightProjection.query m r t x) ∧
                (SizeGate.Gate (SizeGate.threshold D) SizeGate.Mode.binary (WeightProjection.query m r t x) ↔
                  SharedLine.total m x ≤ t)
~~~

### WeightProjection.strict_majority

~~~lean
@WeightProjection.strict_majority : ∀ {r : Nat} {D : Nat → Nat} (a : Nat),
  WeightProjection.DistanceBounds D →
    1 ≤ r →
      let m := 2 * a + 1;
      WeightProjection.Projected m (4 * WeightProjection.top m r + 3) (WeightProjection.query m r a) ∧
        ∀ (x : WeightProjection.Bits),
          WeightProjection.Binary m x →
            WeightProjection.GapGate D r (WeightProjection.query m r a x) ∧
              (¬SizeGate.Gate (SizeGate.threshold D) SizeGate.Mode.binary (WeightProjection.query m r a x) ↔
                m < 2 * SharedLine.total m x)
~~~

## slider

### Physical.Guarded.chain

~~~lean
@Physical.Guarded.chain : ∀ {I G T : Type} [inst : DecidableEq I] [inst_1 : DecidableEq G] [inst_2 : DecidableEq T]
  {d : AIG.Circuit I G} {is : DirectedTRVB.Enum I} {gs : DirectedTRVB.Enum G} {f : ArcNet.Network T}
  {φ : AIG.Vertex (Option I) (Option G) → T} {p : AIG.Guard.Plan d is gs f φ} {r : Physical.RootPlan} {k : Nat}
  {β : Physical.Pos k} {B : Physical.Board k} (l : AIG.Layers d),
  Physical.Logic.Index r p Option.none →
    Physical.RootStatic r β B →
      Upper.Network.Dual.Complete r →
        Physical.Guarded.Placed l p r k →
          r.bias = 1 →
            TileCharge.flaggedCount r.sw.active r.body = 0 →
              ∃ qs,
                Physical.Walk β B β qs id β ∧
                  Physical.BothEnds β qs Bool.true ∧
                    qs.length = r.reference ∧
                      Physical.ProperGeodesics β B qs ∧
                        (Physical.ShortestClosed β B qs ↔ ¬∃ x, AIG.eval l x = Bool.true) ∧
                          ((∃ x, AIG.eval l x = Bool.true) ↔
                              ∃ alt,
                                Physical.ShortestClosed β B alt ∧
                                  alt.length + 2 = qs.length ∧ Physical.BothEnds β alt Bool.false) ∧
                            ∀ (alt : List (Physical.Pos k)),
                              Physical.Walk β B β alt id β →
                                alt.length < qs.length →
                                  alt.length + 2 = qs.length ∧
                                    Physical.BothEnds β alt Bool.false ∧
                                      ¬Physical.sideStep Bool.true ∈ List.map Physical.emb (β :: alt)
~~~

### Physical.Walk.root_lower

~~~lean
@Physical.Walk.root_lower : ∀ {k : Nat} {β : Physical.Pos k} {B : Physical.Board k} {qs : List (Physical.Pos k)}
  {d : Physical.RootPlan},
  Physical.Walk β B β qs id β →
    Physical.RootStatic d β B →
      qs.length ≤ d.limit →
        ∃ i vs,
          Junction.Tree d.g (d.remaining i) vs ∧
            vs.length = d.t ∧
              d.cost i vs ≤ qs.length ∧
                (d.cost i vs = qs.length → ¬(Physical.sideStep !i) ∈ List.map Physical.emb (β :: qs))
~~~

### Upper.Network.Dual.reference

~~~lean
@Upper.Network.Dual.reference : ∀ {d : Physical.RootPlan} {n : Nat} {β : Physical.Pos n} {B : Physical.Board n}
  {vs : List Nat},
  Physical.RootStatic d β B →
    Upper.Network.Dual.Complete d →
      Upper.Network.Dual.Drawn d n →
        d.bias = 1 →
          Junction.Tree d.g (d.remaining Bool.true) vs →
            d.sw.distance vs d.body = 0 →
              ∃ qs,
                Physical.Walk β B β qs id β ∧
                  qs.length = d.reference ∧
                    Physical.BothEnds β qs Bool.true ∧
                      Physical.ProperGeodesics β B qs ∧
                        (Physical.ShortestClosed β B qs ↔
                            ¬∃ ws, Junction.Tree d.g (d.remaining Bool.false) ws ∧ d.sw.distance ws d.body = 0) ∧
                          ∀ (alt : List (Physical.Pos n)),
                            Physical.Walk β B β alt id β →
                              alt.length < qs.length →
                                alt.length + 2 = qs.length ∧
                                  Physical.BothEnds β alt Bool.false ∧
                                    ¬Physical.sideStep Bool.true ∈ List.map Physical.emb (β :: alt)
~~~

## spread

### BoardSpread.explicit_tail

~~~lean
BoardSpread.explicit_tail : ∀ (n : Nat),
  5 ≤ n →
    (∃ M B, SampleFlux.Roster (ExactShift.Regular n) M B) ∧
      ∃ D E,
        D ^ 5 ≤ BoardSpread.limitC ^ 5 * (n ^ 12 * (n.log2 + 2) ^ 25) ∧
          n ^ 4 * (n.log2 + 1) ^ 50 ≤ 20 ^ 50 * E ^ 5 ∧
            ∀ (M : Nat) (B : Nat → SlideCore.Board),
              SampleFlux.Roster (ExactShift.Regular n) M B →
                0 < SampleFlux.readers n M B ∧
                  (2 ^ E *
                      SampleFlux.weighted n M B fun A =>
                        if SampleFlux.rawMD n A + D < SampleFlux.opt n A then 1 else 0) ≤
                    8 * SampleFlux.readers n M B
~~~

### BoardSpread.fold_tail

~~~lean
BoardSpread.fold_tail : ∀ (n : Nat),
  5 ≤ n →
    (∃ M B, SampleFlux.Roster (ExactShift.Regular n) M B) ∧
      ∃ u d,
        u ^ 20 ≤ n ∧
          n < (u + 1) ^ 20 ∧
            d ^ 5 ≤ Ticket.Fold.Unit.C ^ 5 * (n ^ 12 * (n.log2 + 2) ^ 25) ∧
              n.log2 + 1 ≤ 20 * BoardSpread.logWidth (u + 1) ∧
                ∀ (M : Nat) (B : Nat → SlideCore.Board),
                  SampleFlux.Roster (ExactShift.Regular n) M B →
                    0 < SampleFlux.readers n M B ∧
                      (2 ^ ((u + 1) ^ 16 * BoardSpread.logWidth (u + 1) ^ 10) *
                          SampleFlux.weighted n M B fun A =>
                            if
                                SampleFlux.rawMD n A +
                                    BoardSpread.cap n d (u + 1) 28 (BoardSpread.logWidth (u + 1) ^ 5) <
                                  SampleFlux.opt n A then
                              1
                            else 0) ≤
                        8 * SampleFlux.readers n M B
~~~

### BoardSpread.jump_span

Also in / 其他分组　tail

~~~lean
@BoardSpread.jump_span : ∀ {n k : Nat} {a b : SlideCore.Cell} {A B : SlideCore.Board} {L : List SlideCore.Cell},
  5 ≤ n →
    SlideCore.Run n A B a b k →
      ExactShift.Regular n B →
        BoardSpread.diff L A B → SlideCore.Run n A B a b (SlideCore.Finishing.rate n * (L.length + 5))
~~~

### BoardSpread.statistics

~~~lean
BoardSpread.statistics : ∀ (n : Nat),
  5 ≤ n →
    (∃ M B, SampleFlux.Roster (ExactShift.Regular n) M B) ∧
      ∀ (M : Nat) (B : Nat → SlideCore.Board),
        SampleFlux.Roster (ExactShift.Regular n) M B →
          0 < SampleFlux.readers n M B ∧
            BoardSpread.concentration n M B (SampleFlux.opt n) ∧
              BoardSpread.concentration n M B (SampleFlux.rawMD n) ∧
                BoardSpread.concentration n M B (BoardSpread.excess n)
~~~

### BoardSpread.subgaussian

~~~lean
@BoardSpread.subgaussian : ∀ {n M : Nat} {B : Nat → SlideCore.Board} {F : SlideCore.Board → Nat},
  5 ≤ n →
    SampleFlux.Roster (ExactShift.Regular n) M B →
      BoardSpread.stable n F →
        ∀ (s : Nat),
          0 < s → 2 ^ s ^ 2 * BoardSpread.deviation n M B F (BoardSpread.width n s) ≤ 8 * SampleFlux.readers n M B
~~~

### BoardSpread.variance

~~~lean
@BoardSpread.variance : ∀ {n M : Nat} {B : Nat → SlideCore.Board} {F : SlideCore.Board → Nat},
  5 ≤ n →
    SampleFlux.Roster (ExactShift.Regular n) M B →
      BoardSpread.stable n F →
        BoardSpread.varianceBill n M B F ≤
          (SampleFlux.readers n M B * BoardSpread.width n 1) ^ 2 * (41 * SampleFlux.readers n M B)
~~~

### Ticket.Fold.Unit.complete

~~~lean
Ticket.Fold.Unit.complete : ∀ (n : Nat),
  Ticket.Fold.Unit.start ^ 20 ≤ n →
    (∃ M B, SampleFlux.Roster (ExactShift.Regular n) M B) ∧
      ∃ u e g l,
        Freight.Root n l ∧
          Ticket.Fold.Unit.upper n u ^ 5 ≤ Ticket.Fold.Unit.C ^ 5 * (n ^ 12 * (n.log2 + 2) ^ 25) ∧
            (∀ (A : SlideCore.Board) (p : SlideCore.Cell),
                SlideCore.Solvable n A p →
                  SlideCore.Run n A id p (SlideCore.corner n) (Ticket.Fold.Unit.budget e g l A)) ∧
              (∀ (A : SlideCore.Board) (p : SlideCore.Cell),
                  Ticket.Fold.Unit.check e g A →
                    SlideCore.Solvable n A p →
                      SlideCore.Run n A id p (SlideCore.corner n) (Freight.md n A p + Ticket.Fold.Unit.allowance n u)) ∧
                ∀ (M : Nat) (B : Nat → SlideCore.Board),
                  SampleFlux.Roster (ExactShift.Regular n) M B →
                    0 < SampleFlux.readers n M B ∧
                      3 * SampleFlux.weighted n M B (SampleFlux.rawMD n) +
                            SampleFlux.readers n M B * (2 * n + 3 * (n - 1)) =
                          SampleFlux.readers n M B * (2 * n ^ 3) ∧
                        SampleFlux.weighted n M B (SampleFlux.rawMD n) ≤ SampleFlux.weighted n M B (SampleFlux.opt n) ∧
                          SampleFlux.weighted n M B (SampleFlux.opt n) ≤
                              SampleFlux.weighted n M B (Ticket.Fold.Unit.budget e g l) ∧
                            SampleFlux.weighted n M B (Ticket.Fold.Unit.budget e g l) ≤
                                SampleFlux.weighted n M B (SampleFlux.rawMD n) +
                                  SampleFlux.readers n M B * Ticket.Fold.Unit.upper n u ∧
                              (Ticket.Fold.Unit.factorE u *
                                    SampleFlux.weighted n M B fun A => Ticket.indicator ¬Ticket.Fold.Unit.check e g A) ≤
                                  2 * SampleFlux.readers n M B ∧
                                (Ticket.Fold.Unit.factorE u *
                                      SampleFlux.weighted n M B fun A =>
                                        Ticket.indicator
                                          (SampleFlux.rawMD n A + Ticket.Fold.Unit.allowance n u <
                                            Ticket.Fold.Unit.budget e g l A)) ≤
                                    2 * SampleFlux.readers n M B ∧
                                  (Ticket.Fold.Unit.factorE u *
                                      SampleFlux.weighted n M B fun A =>
                                        Ticket.indicator
                                          (SampleFlux.rawMD n A + Ticket.Fold.Unit.allowance n u <
                                            SampleFlux.opt n A)) ≤
                                    2 * SampleFlux.readers n M B
~~~

### Ticket.Fold.Unit.main

~~~lean
Ticket.Fold.Unit.main : ∀ (n : Nat),
  5 ≤ n →
    (∃ M B, SampleFlux.Roster (ExactShift.Regular n) M B) ∧
      ∃ u d F,
        u ^ 20 ≤ n ∧
          n < (u + 1) ^ 20 ∧
            d ^ 5 ≤ Ticket.Fold.Unit.C ^ 5 * (n ^ 12 * (n.log2 + 2) ^ 25) ∧
              (∀ (A : SlideCore.Board) (p : SlideCore.Cell),
                  SlideCore.Solvable n A p → SlideCore.Run n A id p (SlideCore.corner n) (F A)) ∧
                ∀ (M : Nat) (B : Nat → SlideCore.Board),
                  SampleFlux.Roster (ExactShift.Regular n) M B →
                    0 < SampleFlux.readers n M B ∧
                      3 * SampleFlux.weighted n M B (SampleFlux.rawMD n) +
                            SampleFlux.readers n M B * (2 * n + 3 * (n - 1)) =
                          SampleFlux.readers n M B * (2 * n ^ 3) ∧
                        SampleFlux.weighted n M B (SampleFlux.rawMD n) ≤ SampleFlux.weighted n M B (SampleFlux.opt n) ∧
                          SampleFlux.weighted n M B (SampleFlux.opt n) ≤ SampleFlux.weighted n M B F ∧
                            SampleFlux.weighted n M B F ≤
                                SampleFlux.weighted n M B (SampleFlux.rawMD n) + SampleFlux.readers n M B * d ∧
                              (Ticket.Fold.Unit.factorE u *
                                    SampleFlux.weighted n M B fun A =>
                                      Ticket.indicator (SampleFlux.rawMD n A + d < F A)) ≤
                                  2 * SampleFlux.readers n M B ∧
                                (Ticket.Fold.Unit.factorE u *
                                    SampleFlux.weighted n M B fun A =>
                                      Ticket.indicator (SampleFlux.rawMD n A + d < SampleFlux.opt n A)) ≤
                                  2 * SampleFlux.readers n M B
~~~

## square

### LiteralLength.standard_length

~~~lean
@LiteralLength.standard_length : ∀ {A B : LiteralLength.Digits} {neg : Bool} {m t r : Nat},
  LiteralLength.Computes A B LiteralLength.standard neg m t →
    LiteralLength.Canonical A m →
      LiteralLength.Wide A B m r → 1 ≤ r → 88 * r + 4 ≤ m → 2 * t ≤ m → m ≤ 2 * t + 2 → m * m ≤ 1024 * (A.len + B.len)
~~~

### SmallPrime.exists_prime

~~~lean
SmallPrime.exists_prime : ∀ (m : Nat), ∃ p, m < p ∧ 64 < p ∧ p ≤ 128 * (m + 64) ∧ SmallPrime.Prime p
~~~

### SquareProjection.gap_unique

~~~lean
@SquareProjection.gap_unique : ∀ {m i j k l : Nat},
  i < j →
    j < m →
      k < l →
        l < m →
          SquareProjection.f m j - SquareProjection.f m i = SquareProjection.f m l - SquareProjection.f m k →
            i = k ∧ j = l
~~~

### SquareProjection.slider_majority

~~~lean
@SquareProjection.slider_majority : ∀ {r : Nat} (a : Nat),
  1 ≤ r →
    let m := 2 * a + 1;
    WeightProjection.Projected m (4 * SquareProjection.top m r + 3) (SquareProjection.query m r a) ∧
      ∀ (x : WeightProjection.Bits),
        WeightProjection.Binary m x →
          WeightProjection.GapGate SizeGate.slider r (SquareProjection.query m r a x) ∧
            (¬SizeGate.Gate (SizeGate.threshold SizeGate.slider) SizeGate.Mode.binary (SquareProjection.query m r a x) ↔
              m < 2 * SharedLine.total m x)
~~~

### SquareProjection.slider_projection

~~~lean
@SquareProjection.slider_projection : ∀ {m r t : Nat},
  t < m →
    1 ≤ r →
      WeightProjection.Projected m (4 * SquareProjection.top m r + 3) (SquareProjection.query m r t) ∧
        ∀ (x : WeightProjection.Bits),
          WeightProjection.Binary m x →
            WeightProjection.GapGate SizeGate.slider r (SquareProjection.query m r t x) ∧
              (SizeGate.Gate (SizeGate.threshold SizeGate.slider) SizeGate.Mode.binary
                  (SquareProjection.query m r t x) ↔
                SharedLine.total m x ≤ t)
~~~

### SquareProjection.slider_quadratic

~~~lean
@SquareProjection.slider_quadratic : ∀ {m r t : Nat},
  t < m →
    1 ≤ r →
      ∃ L q,
        L ≤ SquareProjection.sideCost r * m ^ 2 ∧
          WeightProjection.Projected m L q ∧
            ∀ (x : WeightProjection.Bits),
              WeightProjection.Binary m x →
                WeightProjection.GapGate SizeGate.slider r (q x) ∧
                  (SizeGate.Gate (SizeGate.threshold SizeGate.slider) SizeGate.Mode.binary (q x) ↔
                    SharedLine.total m x ≤ t)
~~~

## stair

### MDFlow.Input.Area.compile

~~~lean
@MDFlow.Input.Area.compile : ∀ {cs : MDFlow.Input.Raw} {N c : Nat},
  MDFlow.Input.Three cs →
    ∀ (s : MDFlow.Input.Area.newSide cs ≤ N) (f : MDFlow.Input.Area.fits N c),
      MDFlow.Input.Area.Answer cs N c (MDFlow.Input.Area.board cs N c s f) (MDFlow.Input.Area.supplied cs N c s f)
~~~

### MDFlow.Input.Area.slope

~~~lean
@MDFlow.Input.Area.slope : ∀ {cs : MDFlow.Input.Raw},
  MDFlow.Input.Three cs →
    ∀ (a b : Nat) (p : 0 < b) (u : 128 * a ≤ b),
      let N := MDFlow.Input.Area.newSide cs;
      let c := MDFlow.Input.Area.quota a b N;
      let f := ⋯;
      MDFlow.Input.Area.Answer cs N c (MDFlow.Input.Area.board cs N c ⋯ f) (MDFlow.Input.Area.supplied cs N c ⋯ f)
~~~

### MDFlow.Input.Batch.Expansion.exact_iff

~~~lean
@MDFlow.Input.Batch.Expansion.exact_iff : ∀ {k : Nat} {B : MDFlow.Input.Batch k} (E : B.Expansion) (h : Nat),
  E.optimal (E.sum + 2 * (E.t + h)) ↔ B.errors = h
~~~

### MDFlow.Input.Batch.Expansion.word_ok

~~~lean
@MDFlow.Input.Batch.Expansion.word_ok : ∀ {k : Nat} {B : MDFlow.Input.Batch k} (E : B.Expansion),
  MDStair.Track E.board E.word (Belt.Reversed.rowGoal E.N) ∧ E.word.length = E.sum + (2 * k + 2 * E.t)
~~~

### MDFlow.Input.Batch.result

~~~lean
@MDFlow.Input.Batch.result : ∀ {k : Nat} (B : MDFlow.Input.Batch k),
  MDStair.Result B.group (fun i => MDFlow.Input.lost (B.forms i)) B.board (4 * (k * B.step))
~~~

### MDFlow.Input.Batch.supplied_ok

~~~lean
@MDFlow.Input.Batch.supplied_ok : ∀ {k : Nat} (B : MDFlow.Input.Batch k),
  MDStair.Track B.board B.supplied (Belt.Reversed.rowGoal B.side) ∧ B.supplied.length = B.M + 2 * k
~~~

### MDFlow.Input.Fraction.feedback

~~~lean
MDFlow.Input.Fraction.feedback : ∀ (cs : MDFlow.Input.Raw) (c : Nat)
  (k : MDFlow.Input.Area.fits (MDFlow.Input.Area.newSide cs) c),
  Geo.score (MDFlow.Input.Area.newSide cs) (MDFlow.Input.Area.board cs (MDFlow.Input.Area.newSide cs) c ⋯ k) =
    MDFlow.Input.Fraction.base cs + 4 * (c / 2)
~~~

### MDFlow.Input.Fraction.match_score

~~~lean
@MDFlow.Input.Fraction.match_score : ∀ {a b : Nat} (S : Nat),
  0 < b → 16 * a ≤ b → a * (S + 4 * MDFlow.Input.Fraction.level a b S) / b / 2 = MDFlow.Input.Fraction.level a b S
~~~

### MDFlow.Input.Pair.both_sat

~~~lean
@MDFlow.Input.Pair.both_sat : ∀ {f g : MDFlow.Input.Raw},
  MDFlow.Input.Sat (MDFlow.Input.Pair.both f g) ↔ MDFlow.Input.Sat f ∧ MDFlow.Input.Sat g
~~~

### MDFlow.Input.Pair.fixed

~~~lean
MDFlow.Input.Pair.fixed : ∀ (t : Nat) (f g : MDFlow.Input.Raw) (a : MDFlow.Input.Three f) (b : MDFlow.Input.Three g),
  let B := MDFlow.Input.Pair.instanceOf t f g a b;
  B.optimal (B.M + 2 * (t + 1)) ↔ MDFlow.Input.Sat f ∧ ¬MDFlow.Input.Sat g
~~~

### MDFlow.Input.Pair.yes_word

~~~lean
@MDFlow.Input.Pair.yes_word : ∀ {f g : MDFlow.Input.Raw} (u : MDFlow.Input.Three f) (v : MDFlow.Input.Three g)
  (E : (MDFlow.Input.Pair.duo u v).Expansion),
  MDStair.Track E.board E.word (Belt.Reversed.rowGoal E.N) ∧ E.word.length = E.sum + 2 * (E.t + 1) + 2
~~~

### MDStair.Ring.bare

~~~lean
@MDStair.Ring.bare : ∀ {k N r : Nat} {n : Fin k → Nat} (R : MDStair.Ring n N r), R.Bare R.base
~~~

### MDStair.Snake.cost

~~~lean
@MDStair.Snake.cost : ∀ {n N : Nat},
  MDStair.Snake.Fit n N → (MDStair.Snake.route n N).length + 1 = MDStair.Snake.price N
~~~

### MDStair.Snake.finish

~~~lean
@MDStair.Snake.finish : ∀ {n N t : Nat} {X : Belt.Reversed.Normal n} {w : List Parking.Pos}
  (R : MDStair.Ring (MDStair.Snake.sizes n t) N 1),
  OptimalSearch.Sliding.Hard.Filled n X →
    X.snd = MDPad.corner n →
      (∀ (i : Belt.Reversed.Number n), Geo.weight (Belt.Reversed.rowGoal n) X i ≤ 2) →
        MDStair.Track X w (Belt.Reversed.rowGoal n) → w.length = Geo.score n X + 2 → MDStair.Snake.Result R X w
~~~

### MDStair.Snake.make

~~~lean
MDStair.Snake.make : (n N t : Nat) →
  0 < n → 64 ≤ N → 4 * n ≤ N → 256 * t ≤ N * N → MDStair.Ring (MDStair.Snake.sizes n t) N 1
~~~

### MDStair.Snake.price_bound

~~~lean
@MDStair.Snake.price_bound : ∀ {N : Nat}, 1024 ≤ N → 10 * MDStair.Snake.price N ≤ N * N
~~~

### MDStair.Snake.separation

~~~lean
@MDStair.Snake.separation : ∀ {z : Parking.Pos} {t n N : Nat},
  MDStair.Snake.Space n N t →
    ∀ (a b : Fin (t + 1)),
      MDStair.Near 1 (MDStair.Snake.sizes n t a) (MDStair.Snake.gate n N t a) z →
        MDStair.Near 1 (MDStair.Snake.sizes n t b) (MDStair.Snake.gate n N t b) z → a = b
~~~

## steer

### BoardSpread.Steer.apply_eq

~~~lean
@BoardSpread.Steer.apply_eq : ∀ {n r : Nat} {B : SlideCore.Board},
  5 ≤ n →
    r ≤ n * n →
      ExactShift.Regular n B →
        ∀ (L : List Ticket.Watch) (z : Nat) (A X : SlideCore.Board),
          BoardSpread.Steer.applyRow n z L r A B X = BoardSpread.Steer.plan n z (BoardSpread.Steer.fault n L) r A B X
~~~

### BoardSpread.Steer.argmax_eq

~~~lean
BoardSpread.Steer.argmax_eq : ∀ (f g : Nat → Nat) (t : Nat),
  (∀ (i : Nat), i < t + 1 → f i = g i) → BoardSpread.Steer.argmax f t = BoardSpread.Steer.best g t
~~~

### BoardSpread.Steer.arrange

~~~lean
@BoardSpread.Steer.arrange : ∀ {n u : Nat} (e : Ticket.Fold.Unit.Big n u) (g : Ticket.Fold.Unit.Fixed n u),
  ∃ L, BoardSpread.Steer.Guard e g L
~~~

### BoardSpread.Steer.at_end

~~~lean
BoardSpread.Steer.at_end : ∀ (n : Nat) (s : SampleFlux.Cut) (A : SlideCore.Board),
  BoardSpread.Steer.fixed n s A 0 = s.count n A
~~~

### BoardSpread.Steer.average

~~~lean
@BoardSpread.Steer.average : ∀ {s z m R H : Nat} (f g : Nat → Nat),
  (∀ (i : Nat), i < m → f i ≤ R) →
    s ≤ SharedLine.total m f →
      0 < s →
        (∀ (i : Nat), i < m → BoardSpread.Steer.keep z R (f i) * g i ≤ H) →
          (z * s * SharedLine.total m fun i => BoardSpread.Steer.pay z R (f i) * g i) ≤ (z ^ 2 + 1) * (m * m) * H
~~~

### BoardSpread.Steer.badCount_eq

~~~lean
@BoardSpread.Steer.badCount_eq : ∀ {n r : Nat} {A : SlideCore.Board},
  5 ≤ n →
    r ≤ n * n →
      ExactShift.Regular n A →
        BoardSpread.Steer.badCount n r A = BoardSpread.mix n (fun X => 1 - SampleFlux.accept n X) r A
~~~

### BoardSpread.Steer.cap

~~~lean
BoardSpread.Steer.cap : ∀ (n z : Nat) (f : SlideCore.Board → Nat) (r : Nat) (A B X : SlideCore.Board),
  (BoardSpread.Steer.plan n z f r A B X).fst ≤ r
~~~

### BoardSpread.Steer.consult_eq

~~~lean
@BoardSpread.Steer.consult_eq : ∀ {n r : Nat} (w : Ticket.Watch),
  r ≤ n * n →
    ∀ (A : SlideCore.Board),
      BoardSpread.Steer.consult n w r A = BoardSpread.mix n (fun X => Ticket.indicator ¬w.pass n X) r A
~~~

### BoardSpread.Steer.curve

~~~lean
@BoardSpread.Steer.curve : ∀ {s W : Nat},
  s ≤ W → ∀ (z : Nat), z * s * (z * W + (z + 1) * (W - s)) ≤ (z ^ 2 + 1) * (W * W)
~~~

### BoardSpread.Steer.dimensions

~~~lean
@BoardSpread.Steer.dimensions : ∀ {n u : Nat},
  n < (u + 1) ^ 20 →
    n * n ≤ BoardSpread.Steer.power u * BoardSpread.Steer.step u ^ 2 ∧
      BoardSpread.Steer.step u * (3 * BoardSpread.Steer.power u) ≤ 3 * (2 * ((u + 1) ^ 28 * BoardSpread.Steer.weight u))
~~~

### BoardSpread.Steer.every_size

~~~lean
BoardSpread.Steer.every_size : ∀ (n : Nat),
  5 ≤ n → (∃ M P, SampleFlux.Roster (ExactShift.Regular n) M P) ∧ ∃ d t F, BoardSpread.Steer.Joint n d t F
~~~

### BoardSpread.Steer.execute_eq

~~~lean
@BoardSpread.Steer.execute_eq : ∀ {n : Nat},
  5 ≤ n →
    ∀ (z : Nat) (L : List Ticket.Watch) (X : SlideCore.Board),
      BoardSpread.Steer.execute n z L X = BoardSpread.Steer.output n z (BoardSpread.Steer.fault n L) X
~~~

### BoardSpread.Steer.expand

~~~lean
@BoardSpread.Steer.expand : ∀ {n r : Nat} {A : SlideCore.Board},
  ExactShift.Regular n A →
    r < n * n →
      ∀ (B : SlideCore.Board) (z : Nat) (f : SlideCore.Board → Nat),
        let v := BoardSpread.Steer.row n f r B;
        BoardSpread.Steer.expense n z f (r + 1) A B =
          SharedLine.total (r + 1) fun i =>
            BoardSpread.Steer.pay z (BoardSpread.Steer.peak v r) (v i) *
              BoardSpread.Steer.expense n z f r (BoardSpread.take n r i A)
                (BoardSpread.take n r (BoardSpread.Steer.next v z r i) B)
~~~

### BoardSpread.Steer.expected

~~~lean
@BoardSpread.Steer.expected : ∀ {n M z : Nat} {P : Nat → SlideCore.Board} {f : SlideCore.Board → Nat},
  SampleFlux.Roster (ExactShift.Regular n) M P →
    BoardSpread.Steer.ready n f →
      0 < z →
        (z ^ (n * n) *
            SharedLine.total M fun i => BoardSpread.Steer.cost z (n * n) (BoardSpread.Steer.output n z f (P i)).fst) ≤
          4 * M * (z ^ 2 + 1) ^ (n * n)
~~~

### BoardSpread.Steer.failures_eq

~~~lean
@BoardSpread.Steer.failures_eq : ∀ {n r : Nat} {A : SlideCore.Board},
  r ≤ n * n →
    ExactShift.Regular n A →
      ∀ (L : List Ticket.Watch), BoardSpread.Steer.failures n r A L = BoardSpread.mix n (Ticket.loss n L) r A
~~~

### BoardSpread.Steer.fetch

~~~lean
@BoardSpread.Steer.fetch : ∀ {i m : Nat} {α : Type} (f : Nat → α) (z : α),
  i < m → (BoardSpread.Steer.build m f).getD i z = f i
~~~

### BoardSpread.Steer.few_changes

~~~lean
@BoardSpread.Steer.few_changes : ∀ {n u i : Nat},
  n < (u + 1) ^ 20 →
    i < BoardSpread.Steer.step u * (3 * BoardSpread.Steer.power u) →
      BoardSpread.spare n (2 * i) ≤ 264000 * n * ((u + 1) ^ 28 * BoardSpread.Steer.weight u)
~~~

### BoardSpread.Steer.flow

~~~lean
BoardSpread.Steer.flow : ∀ (n : Nat) (f : SlideCore.Board → Nat) (r : Nat) (B : SlideCore.Board),
  BoardSpread.Steer.score n f (r + 1) B ≤ SharedLine.total (r + 1) (BoardSpread.Steer.row n f r B)
~~~

### BoardSpread.Steer.gain

~~~lean
@BoardSpread.Steer.gain : ∀ {n r i : Nat} (s : SampleFlux.Cut) (A : SlideCore.Board),
  r < n * n →
    i < r + 1 →
      BoardSpread.Steer.fixed n s (BoardSpread.take n r i A) r =
        BoardSpread.Steer.fixed n s A (r + 1) + BoardSpread.Steer.source n s r * BoardSpread.Steer.mark n s A i
~~~

### BoardSpread.Steer.global

~~~lean
@BoardSpread.Steer.global : ∀ {n M z r : Nat} {P : Nat → SlideCore.Board} {f : SlideCore.Board → Nat},
  SampleFlux.Roster (ExactShift.Regular n) M P →
    BoardSpread.Steer.ready n f →
      0 < z → n * n ≤ r * z ^ 2 → (2 ^ r * SharedLine.total M fun i => BoardSpread.Steer.unlikely n z r f (P i)) ≤ 4 * M
~~~

### BoardSpread.Steer.group

~~~lean
BoardSpread.Steer.group : ∀ (r : Nat) (g : Nat → Bool) (a b : Nat),
  (SharedLine.total r fun i => if g i = Bool.true then a else b) =
    SampleFlux.tally r g * a + (r - SampleFlux.tally r g) * b
~~~

### BoardSpread.Steer.half_free

~~~lean
@BoardSpread.Steer.half_free : ∀ {n r : Nat} {A : SlideCore.Board},
  5 ≤ n →
    r ≤ n * n →
      3 ≤ r → ExactShift.Regular n A → 2 * BoardSpread.mix n (BoardSpread.Steer.miss n) r A = BoardSpread.mass r
~~~

### BoardSpread.Steer.lookup_eq

~~~lean
@BoardSpread.Steer.lookup_eq : ∀ {n r i : Nat} {A X : SlideCore.Board},
  ExactShift.Regular n A →
    ExactShift.Regular n X →
      r < n * n → i < r + 1 → BoardSpread.agree n r (BoardSpread.take n r i A) X → BoardSpread.Steer.lookup n r A X = i
~~~

### BoardSpread.Steer.lose

~~~lean
@BoardSpread.Steer.lose : ∀ {n r i : Nat} (s : SampleFlux.Cut) (A : SlideCore.Board),
  r < n * n →
    i < r + 1 →
      BoardSpread.Steer.left n s (BoardSpread.take n r i A) r =
        BoardSpread.Steer.left n s A (r + 1) - BoardSpread.Steer.mark n s A i
~~~

### BoardSpread.Steer.minroute

~~~lean
@BoardSpread.Steer.minroute : ∀ {n u l z : Nat} {X : SlideCore.Board} {p : SlideCore.Cell} {L : List Ticket.Watch}
  {e : Ticket.Fold.Unit.Big n u} {g : Ticket.Fold.Unit.Fixed n u},
  BoardSpread.Steer.Guard e g L →
    0 < z →
      Freight.Root n l →
        SlideCore.Solvable n X p → SlideCore.Run n X id p (SlideCore.corner n) (BoardSpread.Steer.billOf n u l z L X)
~~~

### BoardSpread.Steer.miss_eq

~~~lean
@BoardSpread.Steer.miss_eq : ∀ {n : Nat} {A : SlideCore.Board},
  5 ≤ n → ExactShift.Regular n A → BoardSpread.Steer.miss n A = 1 - SampleFlux.accept n A
~~~

### BoardSpread.Steer.moment

~~~lean
@BoardSpread.Steer.moment : ∀ {n r z : Nat} {A B : SlideCore.Board} {f : SlideCore.Board → Nat},
  ExactShift.Regular n A →
    r ≤ n * n →
      0 < z →
        0 < BoardSpread.Steer.score n f r B →
          BoardSpread.Steer.score n f r B * (z ^ r * BoardSpread.Steer.expense n z f r A B) ≤
            BoardSpread.Steer.money z r
~~~

### BoardSpread.Steer.nearby

~~~lean
@BoardSpread.Steer.nearby : ∀ {n z : Nat} {X : SlideCore.Board} {f : SlideCore.Board → Nat},
  ExactShift.Regular n X →
    0 < BoardSpread.Steer.score n f (n * n) id →
      0 < z →
        let t := BoardSpread.Steer.output n z f X;
        ExactShift.Regular n t.snd ∧ f t.snd = 0 ∧ ∃ K, BoardSpread.diff K X t.snd ∧ K.length ≤ 3 * t.fst
~~~

### BoardSpread.Steer.planned

~~~lean
@BoardSpread.Steer.planned : ∀ {n u l : Nat} (e : Ticket.Fold.Unit.Big n u) (g : Ticket.Fold.Unit.Fixed n u),
  Freight.Root n l →
    ∃ L,
      BoardSpread.Steer.Guard e g L ∧
        BoardSpread.Steer.Joint n (Ticket.Fold.Unit.upper n u) (BoardSpread.Steer.power u)
          (BoardSpread.Steer.billOf n u l (BoardSpread.Steer.step u) L)
~~~

### BoardSpread.Steer.power_bound

~~~lean
@BoardSpread.Steer.power_bound : ∀ {n u : Nat},
  n < (u + 1) ^ 20 →
    n.log2 + 1 ≤ 20 * BoardSpread.logWidth (u + 1) → n ^ 4 * (n.log2 + 1) ^ 50 ≤ 20 ^ 50 * BoardSpread.Steer.power u ^ 5
~~~

### BoardSpread.Steer.quarter

~~~lean
@BoardSpread.Steer.quarter : ∀ {n u M : Nat} {P : Nat → SlideCore.Board},
  Ticket.Fold.Unit.Big n u →
    SampleFlux.Roster (ExactShift.Regular n) M P →
      ∀ (L : List Ticket.Watch),
        4 * L.length ≤ 2 ^ Ticket.Fold.Unit.fail u →
          (∀ (w : Ticket.Watch), w ∈ L → Ticket.Reliable (Ticket.Fold.Unit.fail u) M P (w.pass n) 1) →
            (4 * SharedLine.total M fun i => BoardSpread.Steer.fault n L (P i)) ≤ 3 * M
~~~

### BoardSpread.Steer.ready_start

~~~lean
@BoardSpread.Steer.ready_start : ∀ {n M : Nat} {P : Nat → SlideCore.Board} {f : SlideCore.Board → Nat},
  SampleFlux.Roster (ExactShift.Regular n) M P →
    (4 * SharedLine.total M fun i => f (P i)) ≤ 3 * M → BoardSpread.Steer.ready n f
~~~

### BoardSpread.Steer.reject_eq

~~~lean
BoardSpread.Steer.reject_eq : ∀ (w : Ticket.Watch) (x : Nat), BoardSpread.Steer.reject w x = Ticket.indicator ¬w.ok x
~~~

### BoardSpread.Steer.room_for_moves

~~~lean
@BoardSpread.Steer.room_for_moves : ∀ {n u i : Nat},
  Ticket.Fold.Unit.Big n u →
    i < BoardSpread.Steer.step u * (3 * BoardSpread.Steer.power u) →
      Ticket.Fold.Unit.allowance n u + BoardSpread.spare n (2 * i) ≤ Ticket.Fold.Unit.upper n u
~~~

### BoardSpread.Steer.route

~~~lean
@BoardSpread.Steer.route : ∀ {n u z : Nat} {X : SlideCore.Board} {p : SlideCore.Cell} {L : List Ticket.Watch}
  {e : Ticket.Fold.Unit.Big n u} {g : Ticket.Fold.Unit.Fixed n u},
  BoardSpread.Steer.Guard e g L →
    0 < z →
      SlideCore.Solvable n X p →
        SlideCore.Run n X id p (SlideCore.corner n)
          (SampleFlux.rawMD n X +
            (Ticket.Fold.Unit.allowance n u + BoardSpread.spare n (2 * BoardSpread.Steer.changes n z L X)))
~~~

### BoardSpread.Steer.scarce

~~~lean
@BoardSpread.Steer.scarce : ∀ {n M z r : Nat} {P : Nat → SlideCore.Board} {f : SlideCore.Board → Nat},
  5 ≤ n →
    SampleFlux.Roster (ExactShift.Regular n) M P →
      BoardSpread.Steer.ready n f →
        0 < z →
          n * n ≤ r * z ^ 2 →
            2 ^ r * SampleFlux.weighted n M P (BoardSpread.Steer.unlikely n z r f) ≤ 8 * SampleFlux.readers n M P
~~~

### BoardSpread.Steer.score_fast

~~~lean
@BoardSpread.Steer.score_fast : ∀ {n r : Nat} {A : SlideCore.Board},
  5 ≤ n →
    r ≤ n * n →
      ExactShift.Regular n A →
        ∀ (L : List Ticket.Watch),
          BoardSpread.Steer.fast n L r A = BoardSpread.Steer.score n (BoardSpread.Steer.fault n L) r A
~~~

### BoardSpread.Steer.step_pos

~~~lean
@BoardSpread.Steer.step_pos : ∀ {n r z : Nat} {B : SlideCore.Board} {f : SlideCore.Board → Nat},
  0 < BoardSpread.Steer.score n f (r + 1) B →
    0 < z →
      ∀ (i : Nat),
        0 <
          BoardSpread.Steer.score n f r
            (BoardSpread.take n r (BoardSpread.Steer.next (BoardSpread.Steer.row n f r B) z r i) B)
~~~

### BoardSpread.Steer.strong

~~~lean
@BoardSpread.Steer.strong : ∀ {n u M : Nat} {P : Nat → SlideCore.Board} {L : List Ticket.Watch}
  {e : Ticket.Fold.Unit.Big n u} {g : Ticket.Fold.Unit.Fixed n u},
  BoardSpread.Steer.Guard e g L →
    SampleFlux.Roster (ExactShift.Regular n) M P →
      ∀ (l : Nat),
        2 ^ BoardSpread.Steer.power u *
            SampleFlux.weighted n M P
              (BoardSpread.Steer.exceeds n (Ticket.Fold.Unit.upper n u)
                (BoardSpread.Steer.billOf n u l (BoardSpread.Steer.step u) L)) ≤
          8 * SampleFlux.readers n M P
~~~

### BoardSpread.Steer.table_eq

~~~lean
@BoardSpread.Steer.table_eq : ∀ {n r b c : Nat} (w : Ticket.Watch),
  b ≤ n * n →
    c + r ≤ 2 * (n * n) →
      BoardSpread.Steer.read (BoardSpread.Steer.table n w r) b c = BoardSpread.Steer.countDP n w r b c
~~~

### BoardSpread.Steer.tangent

~~~lean
@BoardSpread.Steer.tangent : ∀ {x R : Nat},
  x ≤ R → ∀ (z : Nat), R * R * BoardSpread.Steer.pay z R x ≤ (z * R + (z + 1) * (R - x)) * BoardSpread.Steer.keep z R x
~~~

### BoardSpread.Steer.valid

~~~lean
@BoardSpread.Steer.valid : ∀ {n r z : Nat} {A B X : SlideCore.Board} {f : SlideCore.Board → Nat}
  {L : List SlideCore.Cell},
  ExactShift.Regular n A →
    ExactShift.Regular n B →
      ExactShift.Regular n X →
        r ≤ n * n →
          BoardSpread.agree n r A X →
            0 < BoardSpread.Steer.score n f r B →
              0 < z →
                BoardSpread.diff L A B →
                  let t := BoardSpread.Steer.plan n z f r A B X;
                  ExactShift.Regular n t.snd ∧
                    f t.snd = 0 ∧ ∃ K, BoardSpread.diff K X t.snd ∧ K.length ≤ L.length + 3 * t.fst
~~~

### BoardSpread.Steer.watch_eq

~~~lean
@BoardSpread.Steer.watch_eq : ∀ {n r : Nat} (w : Ticket.Watch),
  r ≤ n * n →
    ∀ (A : SlideCore.Board),
      BoardSpread.Steer.watch n w r A = BoardSpread.mix n (fun X => Ticket.indicator ¬w.pass n X) r A
~~~

### Ticket.Fold.Guide.screenAll

~~~lean
@Ticket.Fold.Guide.screenAll : ∀ {n k b R s J Q d x h c D : Nat} (g : Ticket.Fold.Guide n k b R s Q J D)
  (f : Ticket.Pieces (k * D) h) {v P w : Nat},
  Ticket.Fold.Guide.Margins n k R Q J c d →
    Q / J + 1 ≤ v * w →
      (∀ (i : Nat), i ≤ h → f.extent (Ticket.Fold.blocks R J) i ≤ P) →
        Ticket.Fold.Guide.realAverage f n s R J (v + w * d) ≤ x →
          Ticket.Screen n d (g.regularSet f c x) (Ticket.Fold.Guide.checks k D R J + (h + 1) * (P + P))
~~~

### Ticket.Fold.Guide.screenFee

~~~lean
@Ticket.Fold.Guide.screenFee : ∀ {n i k b R s J Q d h c D : Nat} (g : Ticket.Fold.Guide n k b R s Q J D)
  (f : Ticket.Pieces (k * D) h) {v P w : Nat},
  Ticket.Fold.Guide.Margins n k R Q J c d →
    Q / J + 1 ≤ v * w →
      ∀ (post : Bool),
        i ≤ h →
          f.extent (Ticket.Fold.blocks R J) i ≤ P →
            Ticket.Screen n d (fun A => g.onlyReal f A post i ≤ Ticket.Fold.Guide.price f R J (v + w * d) i) P
~~~

### Ticket.Fold.Guide.screenSecure

~~~lean
@Ticket.Fold.Guide.screenSecure : ∀ {n k b R s J Q d c D : Nat} (g : Ticket.Fold.Guide n k b R s Q J D),
  Ticket.Fold.Guide.Margins n k R Q J c d →
    Ticket.Screen n d (fun A => g.protectedOK A c) (Ticket.Fold.Guide.checks k D R J)
~~~

### Ticket.Screen.clear

~~~lean
@Ticket.Screen.clear : ∀ {n : Nat} {X : SlideCore.Board} {L : List Ticket.Watch},
  Ticket.loss n L X = 0 → ∀ (w : Ticket.Watch), w ∈ L → w.pass n X
~~~

### Ticket.Screen.expense

~~~lean
@Ticket.Screen.expense : ∀ {n d m : Nat} {B : Nat → SlideCore.Board} (L : List Ticket.Watch),
  (∀ (w : Ticket.Watch), w ∈ L → Ticket.Reliable d m B (w.pass n) 1) →
    (2 ^ d * SharedLine.total m fun i => Ticket.loss n L (B i)) ≤ m * L.length
~~~

## tail

### BoardSpread.average_tail

~~~lean
@BoardSpread.average_tail : ∀ {n M z t D : Nat} {B : Nat → SlideCore.Board},
  5 ≤ n →
    SampleFlux.Roster (ExactShift.Regular n) M B →
      SampleFlux.weighted n M B (SampleFlux.opt n) ≤
          SampleFlux.weighted n M B (SampleFlux.rawMD n) + SampleFlux.readers n M B * D →
        0 < z →
          n * n ≤ t * z ^ 2 →
            ∀ (k : Nat),
              (2 ^ k *
                  SampleFlux.weighted n M B fun A =>
                    if
                        SampleFlux.rawMD n A + (2 * D + 1 + BoardSpread.spare n (z * (2 * t + k))) <
                          SampleFlux.opt n A then
                      1
                    else 0) ≤
                8 * SampleFlux.readers n M B
~~~

### BoardSpread.forty_two

~~~lean
BoardSpread.forty_two : ∀ (n : Nat),
  5 ≤ n →
    (∃ M B, SampleFlux.Roster (ExactShift.Regular n) M B) ∧
      ∃ u d,
        u ^ 17 ≤ n ∧
          n < (u + 1) ^ 17 ∧
            d ^ 17 ≤ Ticket.Scale.C ^ 17 * (n ^ 42 * (n.log2 + 2) ^ 34) ∧
              n.log2 + 1 ≤ 17 * BoardSpread.logWidth (u + 1) ∧
                ∀ (M : Nat) (B : Nat → SlideCore.Board),
                  SampleFlux.Roster (ExactShift.Regular n) M B →
                    0 < SampleFlux.readers n M B ∧
                      (2 ^ ((u + 1) ^ 16 * BoardSpread.logWidth (u + 1) ^ 4) *
                          SampleFlux.weighted n M B fun A =>
                            if
                                SampleFlux.rawMD n A +
                                    BoardSpread.cap n d (u + 1) 25 (BoardSpread.logWidth (u + 1) ^ 2) <
                                  SampleFlux.opt n A then
                              1
                            else 0) ≤
                        8 * SampleFlux.readers n M B
~~~

### BoardSpread.median_tail

~~~lean
@BoardSpread.median_tail : ∀ {n M z t D : Nat} {B : Nat → SlideCore.Board} {c : Nat},
  5 ≤ n →
    SampleFlux.Roster (ExactShift.Regular n) M B →
      M ≤ c * BoardSpread.tallyB M B (BoardSpread.small n D) →
        0 < z →
          n * n ≤ t * z ^ 2 →
            ∀ (k : Nat),
              2 ^ k * BoardSpread.tallyB M B (BoardSpread.large n (D + BoardSpread.spare n (z * (2 * t + k)))) ≤ c * M
~~~

### BoardSpread.moment

~~~lean
@BoardSpread.moment : ∀ {n M z H : Nat} {B : Nat → SlideCore.Board} {X Y : SlideCore.Board → Nat},
  SampleFlux.Roster (ExactShift.Regular n) M B →
    BoardSpread.slow n z X →
      BoardSpread.slow n z Y →
        (∀ (A : SlideCore.Board), ExactShift.Regular n A → X A * Y A ≤ H) →
          (z ^ 2) ^ (n * n) * ((SharedLine.total M fun i => X (B i)) * SharedLine.total M fun i => Y (B i)) ≤
            (z ^ 2 + 1) ^ (n * n) * (M * (M * H))
~~~

### BoardSpread.scale_tail

~~~lean
@BoardSpread.scale_tail : ∀ {n M y a b v D : Nat} {B : Nat → SlideCore.Board},
  5 ≤ n →
    SampleFlux.Roster (ExactShift.Regular n) M B →
      SampleFlux.weighted n M B (SampleFlux.opt n) ≤
          SampleFlux.weighted n M B (SampleFlux.rawMD n) + SampleFlux.readers n M B * D →
        0 < y →
          n ≤ y ^ a →
            b ≤ a →
              0 < v →
                v ≤ y ^ (a - b) →
                  (2 ^ (y ^ (2 * b) * v ^ 2) *
                      SampleFlux.weighted n M B fun A =>
                        if SampleFlux.rawMD n A + BoardSpread.cap n D y (a + b) v < SampleFlux.opt n A then 1 else 0) ≤
                    8 * SampleFlux.readers n M B
~~~

### BoardSpread.sharp

~~~lean
@BoardSpread.sharp : ∀ {n M y D : Nat} {B : Nat → SlideCore.Board},
  5 ≤ n →
    SampleFlux.Roster (ExactShift.Regular n) M B →
      SampleFlux.weighted n M B (SampleFlux.opt n) ≤
          SampleFlux.weighted n M B (SampleFlux.rawMD n) + SampleFlux.readers n M B * D →
        0 < y →
          n ≤ y ^ 20 →
            (2 ^ (y ^ 16 * BoardSpread.logWidth y ^ 10) *
                SampleFlux.weighted n M B fun A =>
                  if
                      SampleFlux.rawMD n A + BoardSpread.cap n D y 28 (BoardSpread.logWidth y ^ 5) <
                        SampleFlux.opt n A then
                    1
                  else 0) ≤
              8 * SampleFlux.readers n M B
~~~

### BoardSpread.tail_bound

~~~lean
@BoardSpread.tail_bound : ∀ {n M z k t T : Nat} {B : Nat → SlideCore.Board} {f L R : SlideCore.Board → Nat} {c : Nat},
  SampleFlux.Roster (ExactShift.Regular n) M B →
    BoardSpread.lip n f →
      (∀ (A : SlideCore.Board), ExactShift.Regular n A → L A = 0 ∨ L A = 1 ∧ f A ≤ T) →
        (∀ (A : SlideCore.Board), ExactShift.Regular n A → R A = 0 ∨ R A = 1 ∧ T + z * (2 * t + k) ≤ f A) →
          0 < z → n * n ≤ t * z ^ 2 → M ≤ c * BoardSpread.tallyB M B L → 2 ^ k * BoardSpread.tallyB M B R ≤ c * M
~~~

### BoardSpread.transfer

~~~lean
@BoardSpread.transfer : ∀ {n d : Nat} {A C : SlideCore.Board} {L : List SlideCore.Cell},
  5 ≤ n →
    SampleFlux.wins n A →
      ExactShift.Regular n C →
        SampleFlux.wins n C →
          BoardSpread.diff L A C →
            L.length ≤ 2 * d →
              SampleFlux.opt n A + SampleFlux.rawMD n C ≤
                SampleFlux.rawMD n A + SampleFlux.opt n C + BoardSpread.spare n d
~~~

## temperature

### Geo.Basin.Heat.all_filled

~~~lean
Geo.Basin.Heat.all_filled : ∀ (n : Nat),
  ∃ ys, OptimalSearch.Distinct ys ∧ ∀ (y : Belt.Reversed.Normal n), y ∈ ys ↔ OptimalSearch.Sliding.Hard.Filled n y
~~~

### Geo.Basin.Heat.balance

~~~lean
@Geo.Basin.Heat.balance : ∀ {n : Nat} {x y : Belt.Reversed.Normal n} {V : List (Belt.Reversed.Normal n)},
  Geo.Basin.Heat.FullSet V →
    ∀ (a b : Nat),
      x ∈ V →
        y ∈ V →
          a ^ Geo.score n x * (a + b) ^ Geo.score n y * Geo.Basin.Heat.jump V a b x y =
            a ^ Geo.score n y * (a + b) ^ Geo.score n x * Geo.Basin.Heat.jump V a b y x
~~~

### Geo.Basin.Heat.bounds

~~~lean
@Geo.Basin.Heat.bounds : ∀ {n L : Nat},
  128 ≤ L → 2 ^ L ≤ n → Geo.Basin.Heat.Bounds n L (Geo.Basin.Heat.groups n L) (Geo.Basin.Heat.options n L)
~~~

### Geo.Basin.Heat.coeff_directions

~~~lean
@Geo.Basin.Heat.coeff_directions : ∀ {n : Nat} {x : Belt.Reversed.Normal n} {V : List (Belt.Reversed.Normal n)},
  Geo.Basin.Heat.FullSet V →
    x ∈ V →
      ∀ (y : Belt.Reversed.Normal n) (coin : Bool),
        Geo.Basin.Heat.coeff V x y coin =
          if x = y then 4 - (Geo.Basin.Heat.moves x coin).length
          else if Geo.Basin.Heat.allowed x coin y = Bool.true then 1 else 0
~~~

### Geo.Basin.Heat.cold

~~~lean
@Geo.Basin.Heat.cold : ∀ {n L r t v mass : Nat},
  r * 2 ^ 34 ≤ n * L → t + 1 ≤ 2 ^ (r / 2) → v * 2 ^ (n * L / 16) ≤ (t + 1) * mass → v * 2 ^ r ≤ mass
~~~

### Geo.Basin.Heat.cold_sum

~~~lean
@Geo.Basin.Heat.cold_sum : ∀ {n A B L mass : Nat} {x : Belt.Reversed.Normal n} {ys : List (Belt.Reversed.Normal n)}
  {f : Belt.Reversed.Normal n → Nat},
  OptimalSearch.Sliding.Hard.Filled n x →
    0 < B →
      A * A * (2 ^ 26 * n) ≤ B * B * L →
        128 ≤ L →
          2 ^ L ≤ n →
            n < 2 ^ (L + 1) →
              OptimalSearch.Distinct ys →
                (∀ (y : Belt.Reversed.Normal n), y ∈ ys → Geo.Basin.Heat.C x y) →
                  (∀ (y : Belt.Reversed.Normal n),
                      y ∈ ys → f y * B ^ Geo.Basin.displacement n x y ≤ mass * A ^ Geo.Basin.displacement n x y) →
                    Geo.Basin.Heat.sum ys f * 2 ^ (n * L / 16) ≤ mass
~~~

### Geo.Basin.Heat.family_bounds

~~~lean
@Geo.Basin.Heat.family_bounds : ∀ {n L : Nat},
  128 ≤ L →
    2 ^ L ≤ n →
      let r := Geo.Basin.Heat.groups n L;
      let s := Geo.Basin.Heat.options n L;
      ∃ l,
        OptimalSearch.Distinct l ∧
          l.length = s ^ r ∧
            ∀ (x : Belt.Reversed.Normal n),
              x ∈ l →
                OptimalSearch.Sliding.Hard.Filled n x ∧
                  Geo.Basin.Bottom.ready x ∧
                    Geo.score n x = 2 * r ∧
                      (∀ (i : Belt.Reversed.Number n), Geo.weight (Belt.Reversed.rowGoal n) x i ≤ 1) ∧
                        (∀ (y : Parking.Box (Belt.Reversed.Number n)),
                            Parking.RealEdge n x y → Geo.score n y = Geo.score n x + 1) ∧
                          (∀ (k : Nat),
                              OptimalSearch.Walk (Parking.RealEdge n) x k (Belt.Reversed.rowGoal n) →
                                4 * r + 2 * (n / 2 - 1) ≤ k) ∧
                            ∃ k,
                              k ≤ 2816 * n * r ∧ OptimalSearch.Walk (Parking.RealEdge n) x k (Belt.Reversed.rowGoal n)
~~~

### Geo.Basin.Heat.frozen

~~~lean
@Geo.Basin.Heat.frozen : ∀ {n : Nat} {x y : Belt.Reversed.Normal n} {V : List (Belt.Reversed.Normal n)} {b : Nat},
  Geo.Basin.Heat.FullSet V → x ∈ V → y ∈ V → 0 < Geo.Basin.Heat.jump V 0 b x y → Geo.score n y ≤ Geo.score n x
~~~

### Geo.Basin.Heat.full_exists

~~~lean
Geo.Basin.Heat.full_exists : ∀ (n : Nat), ∃ V, Geo.Basin.Heat.FullSet V
~~~

### Geo.Basin.Heat.goal_in

~~~lean
@Geo.Basin.Heat.goal_in : ∀ {n : Nat} {V : List (Belt.Reversed.Normal n)},
  Geo.Basin.Heat.FullSet V → 5 ≤ n → Belt.Reversed.rowGoal n ∈ V
~~~

### Geo.Basin.Heat.held_ne_score

~~~lean
@Geo.Basin.Heat.held_ne_score : ∀ {n : Nat} {x y : Belt.Reversed.Normal n},
  Geo.Basin.Bottom.ready x → 0 < Geo.score n x → Geo.Basin.Bottom.Held x y → y ≠ Belt.Reversed.rowGoal n
~~~

### Geo.Basin.Heat.holds_on_rejection

~~~lean
@Geo.Basin.Heat.holds_on_rejection : ∀ {n : Nat} {x : Belt.Reversed.Normal n} {V : List (Belt.Reversed.Normal n)},
  Geo.Basin.Heat.FullSet V →
    x ∈ V → ∀ (coin : Bool), Geo.Basin.Heat.coeff V x x coin + (Geo.Basin.Heat.moves x coin).length = 4
~~~

### Geo.Basin.Heat.hot

~~~lean
@Geo.Basin.Heat.hot : ∀ {n L r s A B t u v mass : Nat} {α : Type} {l : List α},
  0 < B →
    0 < L →
      l.length = s ^ r →
        2 ^ 28 * n ≤ s * L →
          t + 1 ≤ 2 ^ (r / 2) →
            B * B * L ≤ A * A * (2 ^ 26 * n) →
              l.length * v ≤ (t + 1) * u → u * A ^ (2 * r) ≤ (t + 1) * mass * B ^ (2 * r) → v * 2 ^ r ≤ mass
~~~

### Geo.Basin.Heat.positive

~~~lean
@Geo.Basin.Heat.positive : ∀ {n : Nat} {x y : Belt.Reversed.Normal n} {V : List (Belt.Reversed.Normal n)} {a b : Nat},
  Geo.Basin.Heat.FullSet V → x ∈ V → y ∈ V → 0 < Geo.Basin.Heat.jump V a b x y → x = y ∨ Parking.RealEdge n x y
~~~

### Geo.Basin.Heat.slice_sum

~~~lean
@Geo.Basin.Heat.slice_sum : ∀ {n A B L mass h : Nat} {x : Belt.Reversed.Normal n} {ys : List (Belt.Reversed.Normal n)}
  {f : Belt.Reversed.Normal n → Nat},
  OptimalSearch.Sliding.Hard.Filled n x →
    0 < B →
      A * A * (2 ^ 26 * n) ≤ B * B * L →
        128 ≤ L →
          2 ^ L ≤ n →
            n < 2 ^ (L + 1) →
              OptimalSearch.Distinct ys →
                (∀ (y : Belt.Reversed.Normal n), y ∈ ys → Geo.Basin.Heat.C x y ∧ Geo.Basin.displacement n x y = h) →
                  (∀ (y : Belt.Reversed.Normal n), y ∈ ys → f y * B ^ h ≤ mass * A ^ h) →
                    Geo.Basin.Heat.sum ys f * ((2 * n * n * n + 1) * 2 ^ (n * L / 16)) ≤ mass
~~~

### Geo.Basin.Heat.stochastic

~~~lean
@Geo.Basin.Heat.stochastic : ∀ {n : Nat} {x : Belt.Reversed.Normal n} {V : List (Belt.Reversed.Normal n)},
  Geo.Basin.Heat.FullSet V → ∀ (a b : Nat), x ∈ V → Geo.Basin.Heat.sum V (Geo.Basin.Heat.jump V a b x) = 4 * (a + b)
~~~

### Geo.Basin.Heat.wall

~~~lean
@Geo.Basin.Heat.wall : ∀ {n k : Nat} {x y : Belt.Reversed.Normal n},
  OptimalSearch.Sliding.Hard.Filled n x →
    Geo.Basin.Bottom.ready x →
      OptimalSearch.Walk (Parking.RealEdge n) x k y →
        y ≠ x →
          Geo.score n y ≤ Geo.score n x →
            ∃ u i j,
              OptimalSearch.Walk (Parking.RealEdge n) x i u ∧
                OptimalSearch.Walk (Parking.RealEdge n) u j y ∧
                  i + j = k ∧ Geo.Basin.Bottom.Held x u ∧ n / 2 - 1 ≤ i ∧ Geo.score n x + (n / 2 - 1) ≤ Geo.score n u
~~~

### Geo.Basin.Temp.Poly.uniform

~~~lean
@Geo.Basin.Temp.Poly.uniform : ∀ {α : Type} {t : Nat} (l : List α),
  l ≠ [] →
    ∀ (f : α → Nat → Nat → Nat),
      (∀ (x : α), Geo.Basin.Temp.Poly t (f x)) →
        ∃ x, x ∈ l ∧ ∀ (a b : Nat), l.length * f x a b ≤ (t + 1) * Geo.Basin.Heat.sum l fun y => f y a b
~~~

### Geo.Basin.Temp.Reset.finite_cover

~~~lean
@Geo.Basin.Temp.Reset.finite_cover : ∀ {n r k p q j : Nat} {x : Belt.Reversed.Normal n}
  {V : List (Belt.Reversed.Normal n)},
  Geo.Basin.Heat.FullSet V →
    Geo.Basin.Temp.RealSlow x r →
      Geo.Basin.Temp.Reset.Trials (Geo.Basin.Temp.Reset.Approx V x r j) k p q →
        0 < q ∧ p ≤ q ∧ p * (2 ^ r * 2 ^ j) ≤ q * (k * (2 ^ j + 2 ^ r))
~~~

### Geo.Basin.Temp.Reset.fixed

~~~lean
@Geo.Basin.Temp.Reset.fixed : ∀ {n r a b t : Nat} (V : List (Belt.Reversed.Normal n)) (x : Belt.Reversed.Normal n),
  0 < a + b →
    t ≤ Geo.Basin.Heat.ticks r → Geo.Basin.Temp.Reset.Episode V x r (Geo.Basin.Temp.wins V t x a b) ((4 * (a + b)) ^ t)
~~~

### Geo.Basin.Temp.Reset.product

~~~lean
@Geo.Basin.Temp.Reset.product : ∀ {single : Nat → Nat → Prop} {k p q c e : Nat},
  Geo.Basin.Temp.Reset.Hazard single c e → Geo.Basin.Temp.Reset.Trials single k p q → q * (c - e) ^ k ≤ (q - p) * c ^ k
~~~

### Geo.Basin.Temp.Reset.rational

~~~lean
@Geo.Basin.Temp.Reset.rational : ∀ {n r k p q : Nat} {x : Belt.Reversed.Normal n} {V : List (Belt.Reversed.Normal n)},
  Geo.Basin.Heat.FullSet V →
    Geo.Basin.Temp.Slow x r →
      Geo.Basin.Temp.Reset.Trials (Geo.Basin.Temp.Reset.Episode V x r) k p q →
        0 < q ∧ p ≤ q ∧ p * 2 ^ r ≤ q * k ∧ q * (2 ^ r - 1) ^ k ≤ (q - p) * (2 ^ r) ^ k
~~~

### Geo.Basin.Temp.Reset.real

~~~lean
@Geo.Basin.Temp.Reset.real : ∀ {n r k u v : Nat} {x : Belt.Reversed.Normal n} {V : List (Belt.Reversed.Normal n)},
  Geo.Basin.Heat.FullSet V → Geo.Basin.Temp.RealSlow x r → Geo.Basin.Temp.Reset.Lower V x r k u v → u * 2 ^ r ≤ v * k
~~~

### Geo.Basin.Temp.Reset.short

~~~lean
@Geo.Basin.Temp.Reset.short : ∀ {n r a b u v t : Nat} {x : Belt.Reversed.Normal n} {V : List (Belt.Reversed.Normal n)},
  0 < a + b →
    t ≤ Geo.Basin.Heat.ticks r →
      0 < v → u * (4 * (a + b)) ^ t ≤ v * Geo.Basin.Temp.wins V t x a b → Geo.Basin.Temp.Reset.Episode V x r u v
~~~

### Geo.Basin.Temp.Reset.typical_restart

~~~lean
@Geo.Basin.Temp.Reset.typical_restart : ∀ {n L : Nat},
  128 ≤ L →
    2 ^ L ≤ n →
      n < 2 ^ (L + 1) →
        let r := Geo.Basin.Heat.groups n L;
        let s := Geo.Basin.Heat.options n L;
        let W := Geo.Basin.Heat.members n r (4 * s);
        let bad := Geo.Basin.Temp.exceptions W r;
        W.length = (4 * s) ^ r ∧
          bad.length * 4 ^ r < W.length ∧
            ∀ (x : Belt.Reversed.Normal n),
              x ∈ W →
                ¬x ∈ bad →
                  ∀ (V : List (Belt.Reversed.Normal n)),
                    Geo.Basin.Heat.FullSet V →
                      ∀ (k p q : Nat),
                        (Geo.Basin.Temp.Reset.Trials (Geo.Basin.Temp.Reset.Episode V x r) k p q →
                            p * 2 ^ r ≤ q * k ∧ q * (2 ^ r - 1) ^ k ≤ (q - p) * (2 ^ r) ^ k) ∧
                          (∀ (j : Nat),
                              Geo.Basin.Temp.Reset.Trials (Geo.Basin.Temp.Reset.Approx V x r j) k p q →
                                p * (2 ^ r * 2 ^ j) ≤ q * (k * (2 ^ j + 2 ^ r))) ∧
                            (Geo.Basin.Temp.Reset.Lower V x r k p q → p * 2 ^ r ≤ q * k)
~~~

### Geo.Basin.Temp.Reset.union

~~~lean
@Geo.Basin.Temp.Reset.union : ∀ {single : Nat → Nat → Prop} {k p q c e : Nat},
  Geo.Basin.Temp.Reset.Hazard single c e →
    Geo.Basin.Temp.Reset.Trials single k p q → 0 < q ∧ p ≤ q ∧ p * c ≤ q * (k * e)
~~~

### Geo.Basin.Temp.Rise.advance

~~~lean
@Geo.Basin.Temp.Rise.advance : ∀ {n a i B : Nat} {V : List (Belt.Reversed.Normal n)} {E q : Nat}
  {F F' : Belt.Reversed.Normal n → Nat},
  Geo.Basin.Heat.FullSet V →
    0 < a →
      a ≤ B →
        Geo.Basin.Temp.Rise.Cap E B a q i F V →
          (∀ (y : Belt.Reversed.Normal n),
              y ∈ V → F' y ≤ Geo.Basin.Heat.sum V fun z => F z * Geo.Basin.Heat.jump V a (B - a) z y) →
            Geo.Basin.Temp.Rise.Cap E B a q (i + 1) F' V
~~~

### Geo.Basin.Temp.Rise.all_ramps

~~~lean
@Geo.Basin.Temp.Rise.all_ramps : ∀ {n L : Nat} {V : List (Belt.Reversed.Normal n)},
  Geo.Basin.Heat.FullSet V →
    128 ≤ L →
      2 ^ L ≤ n →
        n < 2 ^ (L + 1) →
          ∀ (menu : List Geo.Basin.Temp.Rise.Ramp),
            let r := Geo.Basin.Heat.groups n L;
            let s := Geo.Basin.Heat.options n L;
            let W := Geo.Basin.Heat.members n r (4 * s);
            (Geo.Basin.Temp.Rise.count W fun x => ∃ p, p ∈ menu ∧ Geo.Basin.Temp.Rise.Soon V p r x) * 4 ^ r ≤
              menu.length * W.length
~~~

### Geo.Basin.Temp.Rise.average

~~~lean
@Geo.Basin.Temp.Rise.average : ∀ {n L r B : Nat} {V U : List (Belt.Reversed.Normal n)} {s : Nat},
  Geo.Basin.Heat.FullSet V →
    Geo.Basin.Temp.Rise.Starts n (2 * r) U →
      128 ≤ L →
        2 ^ L ≤ n →
          n < 2 ^ (L + 1) →
            Geo.Basin.Heat.Bounds n L r s →
              s ^ r ≤ U.length →
                ∀ (A : Geo.Basin.Temp.Rise.Program B) (t : Nat),
                  Geo.Basin.Heat.sum U (Geo.Basin.Temp.Rise.success V A t) * 4 ^ r ≤ (t + 1) * (U.length * (4 * B) ^ t)
~~~

### Geo.Basin.Temp.Rise.bill

~~~lean
@Geo.Basin.Temp.Rise.bill : ∀ {α : Type} {U V : List α} {B : Nat} {T : Geo.Basin.Temp.Rise.Schedule α}
  {G : Geo.Basin.Temp.Rise.Boundary α} {c : Nat},
  (∀ (i : Nat), Geo.Basin.Heat.sum U (Geo.Basin.Temp.Rise.paid V T G i) * c ≤ U.length * B ^ i) →
    ∀ (t : Nat), Geo.Basin.Heat.sum U (Geo.Basin.Temp.Rise.spend V T G B t) * c ≤ (t + 1) * (U.length * B ^ t)
~~~

### Geo.Basin.Temp.Rise.chill_budget

~~~lean
@Geo.Basin.Temp.Rise.chill_budget : ∀ {n L i j B : Nat} {V U : List (Belt.Reversed.Normal n)}
  {A : Geo.Basin.Temp.Rise.Program B} {E : Nat},
  Geo.Basin.Heat.FullSet V →
    Geo.Basin.Temp.Rise.Starts n E U →
      128 ≤ L →
        2 ^ L ≤ n →
          n < 2 ^ (L + 1) →
            Geo.Basin.Temp.Rise.Cut n L B j →
              A.a i < j → Geo.Basin.Temp.Rise.due V U A j i * 2 ^ (n * L / 16) ≤ U.length * (4 * B) ^ i
~~~

### Geo.Basin.Temp.Rise.conserved

~~~lean
@Geo.Basin.Temp.Rise.conserved : ∀ {α : Type} {x : α} {V : List α} {B : Nat} {T : Geo.Basin.Temp.Rise.Schedule α},
  OptimalSearch.Distinct V →
    (∀ (i : Nat), Geo.Basin.Temp.Row V (T i) B) →
      ∀ (G : Geo.Basin.Temp.Rise.Boundary α) (i : Nat),
        x ∈ V → Geo.Basin.Temp.Rise.spend V T G B i x + Geo.Basin.Temp.Rise.escape V T G i x = B ^ i
~~~

### Geo.Basin.Temp.Rise.dominate

~~~lean
@Geo.Basin.Temp.Rise.dominate : ∀ {n B : Nat} {V U : List (Belt.Reversed.Normal n)} {E : Nat},
  Geo.Basin.Heat.FullSet V →
    Geo.Basin.Temp.Rise.Starts n E U →
      ∀ (A : Geo.Basin.Temp.Rise.Program B) (j i : Nat),
        Geo.Basin.Temp.Rise.Cap E B (A.a i) (Min.min (A.a i) j) i (Geo.Basin.Temp.Rise.whole V U A j i) V
~~~

### Geo.Basin.Temp.Rise.double

~~~lean
@Geo.Basin.Temp.Rise.double : ∀ {n : Nat} (V : List (Belt.Reversed.Normal n)) (p : Geo.Basin.Temp.Rise.Ramp)
  (x : Belt.Reversed.Normal n) (t k : Nat),
  2 ^ t * Geo.Basin.Temp.Rise.low V p t k x ≤ Geo.Basin.Temp.Rise.low V p t (k + 1) x ∧
    2 ^ t * Geo.Basin.Temp.Rise.miss V p t k x ≤ Geo.Basin.Temp.Rise.miss V p t (k + 1) x
~~~

### Geo.Basin.Temp.Rise.guarantee

~~~lean
@Geo.Basin.Temp.Rise.guarantee : ∀ {n r : Nat} {V : List (Belt.Reversed.Normal n)} {x : Belt.Reversed.Normal n}
  {p : Geo.Basin.Temp.Rise.Ramp},
  Geo.Basin.Heat.FullSet V →
    x ∈ V →
      ¬Geo.Basin.Temp.Rise.Soon V p r x →
        ∀ (k : Nat),
          let t := Geo.Basin.Heat.ticks r;
          2 ^ r * (2 ^ k * Geo.Basin.Temp.Rise.high V p t k x) ≤ (2 ^ k + 2 ^ r * t) * Geo.Basin.Temp.mass t k
~~~

### Geo.Basin.Temp.Rise.held

~~~lean
@Geo.Basin.Temp.Rise.held : ∀ {n i j B : Nat} {V : List (Belt.Reversed.Normal n)} {x y : Belt.Reversed.Normal n}
  {A : Geo.Basin.Temp.Rise.Program B},
  Geo.Basin.Heat.FullSet V →
    OptimalSearch.Sliding.Hard.Filled n x →
      Geo.Basin.Bottom.ready x →
        A.a i < j → y ∈ V → 0 < Geo.Basin.Temp.Rise.share V A j i x y → Geo.Basin.Bottom.Held x y
~~~

### Geo.Basin.Temp.Rise.hot_budget

~~~lean
@Geo.Basin.Temp.Rise.hot_budget : ∀ {n i j B : Nat} {V U : List (Belt.Reversed.Normal n)}
  {A : Geo.Basin.Temp.Rise.Program B} {E : Nat},
  Geo.Basin.Heat.FullSet V →
    5 ≤ n →
      Geo.Basin.Temp.Rise.Starts n E U → j ≤ A.a i → Geo.Basin.Temp.Rise.due V U A j i * j ^ E ≤ (4 * B) ^ i * B ^ E
~~~

### Geo.Basin.Temp.Rise.lift_hit

~~~lean
@Geo.Basin.Temp.Rise.lift_hit : ∀ {n : Nat} (V : List (Belt.Reversed.Normal n)) (p : Geo.Basin.Temp.Rise.Ramp)
  (x : Belt.Reversed.Normal n) (t k : Nat),
  Geo.Basin.Temp.Rise.low V p t k x ≤ Geo.Basin.Temp.Rise.success V (Geo.Basin.Temp.Rise.light p k) t x
~~~

### Geo.Basin.Temp.Rise.lift_spend

~~~lean
@Geo.Basin.Temp.Rise.lift_spend : ∀ {α : Type} {T T' : Geo.Basin.Temp.Rise.Schedule α} {c B B' : Nat},
  Geo.Basin.Temp.Rise.Covers T T' c →
    c * B ≤ B' →
      ∀ (V : List α) (G : Geo.Basin.Temp.Rise.Boundary α) (i : Nat) (x : α),
        c ^ i * Geo.Basin.Temp.Rise.spend V T G B i x ≤ Geo.Basin.Temp.Rise.spend V T' G B' i x
~~~

### Geo.Basin.Temp.Rise.more_paid

~~~lean
@Geo.Basin.Temp.Rise.more_paid : ∀ {α : Type} {x : α} {V : List α} {B : Nat} {T : Geo.Basin.Temp.Rise.Schedule α}
  {G H : Geo.Basin.Temp.Rise.Boundary α},
  OptimalSearch.Distinct V →
    (∀ (i : Nat), Geo.Basin.Temp.Row V (T i) B) →
      (∀ (i : Nat) (x y : α), G i x y → H i x y) →
        ∀ (i : Nat), x ∈ V → Geo.Basin.Temp.Rise.spend V T G B i x ≤ Geo.Basin.Temp.Rise.spend V T H B i x
~~~

### Geo.Basin.Temp.Rise.narrow

~~~lean
@Geo.Basin.Temp.Rise.narrow : ∀ {n : Nat} {V : List (Belt.Reversed.Normal n)} {x : Belt.Reversed.Normal n},
  Geo.Basin.Heat.FullSet V →
    x ∈ V →
      ∀ (p : Geo.Basin.Temp.Rise.Ramp) (t k : Nat),
        2 ^ k * Geo.Basin.Temp.Rise.high V p t k x ≤
          2 ^ k * Geo.Basin.Temp.Rise.low V p t k x + t * Geo.Basin.Temp.mass t k
~~~

### Geo.Basin.Temp.Rise.one_ramp

~~~lean
@Geo.Basin.Temp.Rise.one_ramp : ∀ {n L r : Nat} {V U : List (Belt.Reversed.Normal n)} {s : Nat},
  Geo.Basin.Heat.FullSet V →
    Geo.Basin.Temp.Rise.Starts n (2 * r) U →
      128 ≤ L →
        2 ^ L ≤ n →
          n < 2 ^ (L + 1) →
            Geo.Basin.Heat.Bounds n L r s →
              ∀ (p : Geo.Basin.Temp.Rise.Ramp), Geo.Basin.Temp.Rise.count U (Geo.Basin.Temp.Rise.Soon V p r) < s ^ r
~~~

### Geo.Basin.Temp.Rise.same_bits

~~~lean
@Geo.Basin.Temp.Rise.same_bits : ∀ {n r : Nat} {V U : List (Belt.Reversed.Normal n)} {p : Geo.Basin.Temp.Rise.Ramp},
  (∀ (x : Belt.Reversed.Normal n), x ∈ U → Geo.Basin.Temp.Rise.Soon V p r x) →
    ∃ k, ∀ (x : Belt.Reversed.Normal n), x ∈ U → Geo.Basin.Temp.Rise.fast V (Geo.Basin.Temp.Rise.light p k) r x
~~~

### Geo.Basin.Temp.Rise.small

~~~lean
@Geo.Basin.Temp.Rise.small : ∀ {n L r B : Nat} {V U : List (Belt.Reversed.Normal n)} {s : Nat},
  Geo.Basin.Heat.FullSet V →
    Geo.Basin.Temp.Rise.Starts n (2 * r) U →
      128 ≤ L →
        2 ^ L ≤ n →
          n < 2 ^ (L + 1) →
            Geo.Basin.Heat.Bounds n L r s →
              ∀ (A : Geo.Basin.Temp.Rise.Program B),
                (∀ (x : Belt.Reversed.Normal n), x ∈ U → Geo.Basin.Temp.Rise.fast V A r x) → U.length < s ^ r
~~~

### Geo.Basin.Temp.Rise.threshold

~~~lean
Geo.Basin.Temp.Rise.threshold : ∀ (n L B : Nat), 0 < n → 0 < L → 0 < B → ∃ j, Geo.Basin.Temp.Rise.Cut n L B j
~~~

### Geo.Basin.Temp.Rise.update

~~~lean
@Geo.Basin.Temp.Rise.update : ∀ {n a i B : Nat} {V : List (Belt.Reversed.Normal n)} {E a' : Nat}
  {F : Belt.Reversed.Normal n → Nat},
  Geo.Basin.Temp.Rise.Cap E B a a i F V →
    a ≤ a' →
      0 < a →
        (∀ (y : Belt.Reversed.Normal n), y ∈ V → 0 < F y → E ≤ Geo.score n y) → Geo.Basin.Temp.Rise.Cap E B a' a' i F V
~~~

### Geo.Basin.Temp.binary

~~~lean
@Geo.Basin.Temp.binary : ∀ {n r : Nat} {x : Belt.Reversed.Normal n},
  OptimalSearch.Sliding.Hard.Filled n x → Geo.Basin.Temp.Slow x r → Geo.Basin.Temp.RealSlow x r
~~~

### Geo.Basin.Temp.coarse

~~~lean
@Geo.Basin.Temp.coarse : ∀ {n r : Nat} {V : List (Belt.Reversed.Normal n)} {x : Belt.Reversed.Normal n},
  Geo.Basin.Heat.FullSet V →
    x ∈ V → Geo.Basin.Temp.Slow x r → ∀ (p : Geo.Basin.Temp.Stream) {k : Nat}, 1 ≤ k → Geo.Basin.Temp.Coarse V x p r k
~~~

### Geo.Basin.Temp.cold_event

~~~lean
@Geo.Basin.Temp.cold_event : ∀ {n L a b : Nat} {V : List (Belt.Reversed.Normal n)} {x : Belt.Reversed.Normal n},
  Geo.Basin.Heat.FullSet V →
    x ∈ V →
      Geo.Basin.Bottom.ready x →
        0 < Geo.score n x →
          0 < a + b →
            128 ≤ L →
              2 ^ L ≤ n →
                n < 2 ^ (L + 1) →
                  a * a * (2 ^ 26 * n) ≤ (a + b) * (a + b) * L →
                    ∀ (t : Nat), Geo.Basin.Temp.wins V t x a b * 2 ^ (n * L / 16) ≤ (t + 1) * (4 * (a + b)) ^ t
~~~

### Geo.Basin.Temp.crossing

~~~lean
@Geo.Basin.Temp.crossing : ∀ {α : Type} {x : α} {V : List α} {r : Nat} {T : Geo.Basin.Temp.Matrix α} {goal : α},
  Geo.Basin.Temp.Row V T r →
    ∀ (U : List α) (good : α → Prop),
      (∀ (x : α), x ∈ V → good x → ¬x ∈ U → x ≠ goal) →
        (∀ (x : α), x ∈ V → good x → ¬x ∈ U → ∀ (y : α), y ∈ V → 0 < T x y → good y) →
          ∀ (t : Nat), x ∈ V → good x → Geo.Basin.Temp.hit V T r goal t x ≤ Geo.Basin.Temp.visits V T r U t x
~~~

### Geo.Basin.Temp.detailed

~~~lean
@Geo.Basin.Temp.detailed : ∀ {n a : Nat} {V : List (Belt.Reversed.Normal n)} {x y : Belt.Reversed.Normal n},
  Geo.Basin.Heat.FullSet V →
    0 < a →
      ∀ (b t : Nat),
        x ∈ V →
          y ∈ V →
            a ^ Geo.score n x * (a + b) ^ Geo.score n y * Geo.Basin.Temp.atTime V (Geo.Basin.Heat.jump V a b) t x y =
              a ^ Geo.score n y * (a + b) ^ Geo.score n x * Geo.Basin.Temp.atTime V (Geo.Basin.Heat.jump V a b) t y x
~~~

### Geo.Basin.Temp.goal_bound

~~~lean
@Geo.Basin.Temp.goal_bound : ∀ {α : Type} {U V : List α} {r c b : Nat} {T : Geo.Basin.Temp.Matrix α},
  Geo.Basin.Temp.Row V T r →
    ∀ (goal : α) (t : Nat),
      (∀ (x : α), x ∈ U → x ∈ V) →
        (∀ (i : Nat), (Geo.Basin.Heat.sum U fun x => Geo.Basin.Temp.atTime V T i x goal) * c ≤ r ^ i * b) →
          Geo.Basin.Heat.sum U (Geo.Basin.Temp.hit V T r goal t) * c ≤ (t + 1) * r ^ t * b
~~~

### Geo.Basin.Temp.hard

~~~lean
@Geo.Basin.Temp.hard : ∀ {n L : Nat},
  128 ≤ L →
    2 ^ L ≤ n →
      n < 2 ^ (L + 1) →
        let r := Geo.Basin.Heat.groups n L;
        n * L ≤ r * 2 ^ 36 ∧
          r * 2 ^ 34 ≤ n * L ∧
            0 < r ∧
              ∃ x,
                OptimalSearch.Sliding.Hard.Filled n x ∧
                  Geo.Basin.Bottom.ready x ∧
                    Geo.score n x = 2 * r ∧
                      (∀ (i : Belt.Reversed.Number n), Geo.weight (Belt.Reversed.rowGoal n) x i ≤ 1) ∧
                        (∀ (y : Parking.Box (Belt.Reversed.Number n)),
                            Parking.RealEdge n x y → Geo.score n y = Geo.score n x + 1) ∧
                          (∀ (k : Nat),
                              OptimalSearch.Walk (Parking.RealEdge n) x k (Belt.Reversed.rowGoal n) →
                                4 * r + 2 * (n / 2 - 1) ≤ k) ∧
                            (∃ k,
                                k ≤ 2816 * n * r ∧
                                  OptimalSearch.Walk (Parking.RealEdge n) x k (Belt.Reversed.rowGoal n)) ∧
                              Geo.Basin.Temp.Slow x r
~~~

### Geo.Basin.Temp.hit_poly

~~~lean
@Geo.Basin.Temp.hit_poly : ∀ {α : Type} (V : List α) (T : Nat → Nat → Geo.Basin.Temp.Matrix α),
  (∀ (x y : α), ∃ u v, ∀ (a b : Nat), T a b x y = u * a + v * b) →
    ∀ (g : α) (t : Nat) (x : α), Geo.Basin.Temp.Poly t fun a b => Geo.Basin.Temp.hit V (T a b) (4 * (a + b)) g t x
~~~

### Geo.Basin.Temp.hot_event

~~~lean
@Geo.Basin.Temp.hot_event : ∀ {n a r : Nat} {V U : List (Belt.Reversed.Normal n)},
  Geo.Basin.Heat.FullSet V →
    5 ≤ n →
      0 < a →
        ∀ (b t : Nat),
          OptimalSearch.Distinct U →
            (∀ (x : Belt.Reversed.Normal n), x ∈ U → x ∈ V) →
              (∀ (x : Belt.Reversed.Normal n), x ∈ U → Geo.score n x = 2 * r) →
                (Geo.Basin.Heat.sum U fun x => Geo.Basin.Temp.wins V t x a b) * a ^ (2 * r) ≤
                  (t + 1) * (4 * (a + b)) ^ t * (a + b) ^ (2 * r)
~~~

### Geo.Basin.Temp.independent

~~~lean
@Geo.Basin.Temp.independent : ∀ {n : Nat} (V U : List (Belt.Reversed.Normal n)),
  U ≠ [] →
    ∀ (t : Nat),
      ∃ x,
        x ∈ U ∧
          ∀ (a b : Nat),
            U.length * Geo.Basin.Temp.wins V t x a b ≤
              (t + 1) * Geo.Basin.Heat.sum U fun y => Geo.Basin.Temp.wins V t y a b
~~~

### Geo.Basin.Temp.nest

~~~lean
@Geo.Basin.Temp.nest : ∀ {n : Nat} {V : List (Belt.Reversed.Normal n)} {x : Belt.Reversed.Normal n},
  Geo.Basin.Heat.FullSet V →
    x ∈ V →
      ∀ (p : Geo.Basin.Temp.Stream) (t k : Nat),
        Geo.Basin.Temp.mass t (k + 1) = 2 ^ t * Geo.Basin.Temp.mass t k ∧
          2 ^ t * Geo.Basin.Temp.lower V x p t k ≤ Geo.Basin.Temp.lower V x p t (k + 1) ∧
            Geo.Basin.Temp.lower V x p t (k + 1) ≤ Geo.Basin.Temp.upper V x p t (k + 1) ∧
              Geo.Basin.Temp.upper V x p t (k + 1) ≤ 2 ^ t * Geo.Basin.Temp.upper V x p t k
~~~

### Geo.Basin.Temp.real_typical

~~~lean
@Geo.Basin.Temp.real_typical : ∀ {n L : Nat},
  128 ≤ L →
    2 ^ L ≤ n →
      n < 2 ^ (L + 1) →
        let r := Geo.Basin.Heat.groups n L;
        let s := Geo.Basin.Heat.options n L;
        let W := Geo.Basin.Heat.members n r (4 * s);
        let B := List.filter (fun x => Decidable.decide ¬Geo.Basin.Temp.RealSlow x r) W;
        B.length * 4 ^ r < W.length
~~~

### Geo.Basin.Temp.refine_bits

~~~lean
@Geo.Basin.Temp.refine_bits : ∀ {t : Nat} {F : Nat → Nat → Nat} (p : Geo.Basin.Temp.Stream) (k : Nat),
  Geo.Basin.Temp.Poly t F →
    2 ^ t * F (Geo.Basin.Temp.less p k) (Geo.Basin.Temp.more p k) ≤
      F (Geo.Basin.Temp.less p (k + 1)) (Geo.Basin.Temp.more p (k + 1))
~~~

### Geo.Basin.Temp.reverse_time

~~~lean
@Geo.Basin.Temp.reverse_time : ∀ {α : Type} {V : List α} {T : Geo.Basin.Temp.Matrix α},
  OptimalSearch.Distinct V →
    ∀ {p q : α → Nat},
      Geo.Basin.Temp.Balanced V T p q →
        (∀ (x : α), 0 < p x) →
          (∀ (x : α), 0 < q x) → ∀ (t : Nat), Geo.Basin.Temp.Balanced V (Geo.Basin.Temp.atTime V T t) p q
~~~

### Geo.Basin.Temp.same_wins

~~~lean
@Geo.Basin.Temp.same_wins : ∀ {n : Nat} {V U : List (Belt.Reversed.Normal n)} {x : Belt.Reversed.Normal n},
  Geo.Basin.Heat.FullSet V →
    Geo.Basin.Heat.FullSet U → x ∈ V → ∀ (a b t : Nat), Geo.Basin.Temp.wins V t x a b = Geo.Basin.Temp.wins U t x a b
~~~

### Geo.Basin.Temp.slack

~~~lean
@Geo.Basin.Temp.slack : ∀ {n : Nat} {V : List (Belt.Reversed.Normal n)} {x : Belt.Reversed.Normal n},
  Geo.Basin.Heat.FullSet V →
    x ∈ V →
      ∀ (p : Geo.Basin.Temp.Stream) (t k : Nat),
        2 ^ k * Geo.Basin.Temp.upper V x p t k ≤ 2 ^ k * Geo.Basin.Temp.lower V x p t k + t * Geo.Basin.Temp.mass t k
~~~

### Geo.Basin.Temp.small_bad

~~~lean
@Geo.Basin.Temp.small_bad : ∀ {n L r : Nat} {U : List (Belt.Reversed.Normal n)} {s : Nat},
  128 ≤ L →
    2 ^ L ≤ n →
      n < 2 ^ (L + 1) →
        Geo.Basin.Heat.Bounds n L r s →
          OptimalSearch.Distinct U →
            (∀ (x : Belt.Reversed.Normal n),
                x ∈ U → OptimalSearch.Sliding.Hard.Filled n x ∧ Geo.Basin.Bottom.ready x ∧ Geo.score n x = 2 * r) →
              (∀ (x : Belt.Reversed.Normal n), x ∈ U → ¬Geo.Basin.Temp.Slow x r) → U.length < s ^ r
~~~

### Geo.Basin.Temp.split_mass

~~~lean
@Geo.Basin.Temp.split_mass : ∀ {n : Nat} {V : List (Belt.Reversed.Normal n)} {x : Belt.Reversed.Normal n},
  Geo.Basin.Heat.FullSet V →
    x ∈ V → ∀ (t a b : Nat), Geo.Basin.Temp.wins V t x a b + Geo.Basin.Temp.fails V t x a b = (4 * (a + b)) ^ t
~~~

### Geo.Basin.Temp.to_goal

~~~lean
@Geo.Basin.Temp.to_goal : ∀ {n a r : Nat} {V : List (Belt.Reversed.Normal n)} {x : Belt.Reversed.Normal n},
  Geo.Basin.Heat.FullSet V →
    0 < a →
      ∀ (b t : Nat),
        x ∈ V →
          Belt.Reversed.rowGoal n ∈ V →
            Geo.score n x = r →
              Geo.Basin.Temp.atTime V (Geo.Basin.Heat.jump V a b) t x (Belt.Reversed.rowGoal n) * a ^ r =
                Geo.Basin.Temp.atTime V (Geo.Basin.Heat.jump V a b) t (Belt.Reversed.rowGoal n) x * (a + b) ^ r
~~~

### Geo.Basin.Temp.total_mass

~~~lean
@Geo.Basin.Temp.total_mass : ∀ {α : Type} {x : α} {V : List α} {r : Nat} {T : Geo.Basin.Temp.Matrix α},
  OptimalSearch.Distinct V →
    Geo.Basin.Temp.Row V T r → ∀ (t : Nat), x ∈ V → Geo.Basin.Heat.sum V (Geo.Basin.Temp.atTime V T t x) = r ^ t
~~~

### Geo.Basin.Temp.typical

~~~lean
@Geo.Basin.Temp.typical : ∀ {n L : Nat},
  128 ≤ L →
    2 ^ L ≤ n →
      n < 2 ^ (L + 1) →
        let r := Geo.Basin.Heat.groups n L;
        let s := Geo.Basin.Heat.options n L;
        let W := Geo.Basin.Heat.members n r (4 * s);
        OptimalSearch.Distinct W ∧
          W.length = (4 * s) ^ r ∧
            (Geo.Basin.Temp.exceptions W r).length * 4 ^ r < W.length ∧
              ∀ (x : Belt.Reversed.Normal n),
                x ∈ W →
                  OptimalSearch.Sliding.Hard.Filled n x ∧
                    Geo.Basin.Bottom.ready x ∧
                      Geo.score n x = 2 * r ∧
                        (∀ (i : Belt.Reversed.Number n), Geo.weight (Belt.Reversed.rowGoal n) x i ≤ 1) ∧
                          (∀ (y : Parking.Box (Belt.Reversed.Number n)),
                              Parking.RealEdge n x y → Geo.score n y = Geo.score n x + 1) ∧
                            (∀ (k : Nat),
                                OptimalSearch.Walk (Parking.RealEdge n) x k (Belt.Reversed.rowGoal n) →
                                  4 * r + 2 * (n / 2 - 1) ≤ k) ∧
                              ∃ k,
                                k ≤ 2816 * n * r ∧ OptimalSearch.Walk (Parking.RealEdge n) x k (Belt.Reversed.rowGoal n)
~~~

### Geo.Basin.Temp.uniform

~~~lean
@Geo.Basin.Temp.uniform : ∀ {n L t r : Nat} {V U : List (Belt.Reversed.Normal n)} {s : Nat},
  Geo.Basin.Heat.FullSet V →
    128 ≤ L →
      2 ^ L ≤ n →
        n < 2 ^ (L + 1) →
          Geo.Basin.Heat.Bounds n L r s →
            OptimalSearch.Distinct U →
              s ^ r ≤ U.length →
                (∀ (x : Belt.Reversed.Normal n), x ∈ U → x ∈ V) →
                  (∀ (x : Belt.Reversed.Normal n), x ∈ U → Geo.Basin.Bottom.ready x) →
                    (∀ (x : Belt.Reversed.Normal n), x ∈ U → Geo.score n x = 2 * r) →
                      t + 1 ≤ 2 ^ (r / 2) →
                        ∃ x,
                          x ∈ U ∧ ∀ (a b : Nat), 0 < a + b → Geo.Basin.Temp.wins V t x a b * 2 ^ r ≤ (4 * (a + b)) ^ t
~~~

### Geo.Basin.Temp.uphill

~~~lean
@Geo.Basin.Temp.uphill : ∀ {n a b : Nat} {V : List (Belt.Reversed.Normal n)} {x y : Belt.Reversed.Normal n},
  Geo.Basin.Heat.FullSet V →
    0 < a + b →
      ∀ (t : Nat),
        x ∈ V →
          y ∈ V →
            ∀ {k : Nat},
              Geo.score n y = Geo.score n x + k →
                Geo.Basin.Temp.atTime V (Geo.Basin.Heat.jump V a b) t x y * (a + b) ^ k ≤ (4 * (a + b)) ^ t * a ^ k
~~~

## torus

### LoopLock.Compare.compare_size

~~~lean
@LoopLock.Compare.compare_size : ∀ {xs ys : List LoopLock.SAT.Raw},
  LoopLock.Compare.Proper xs →
    LoopLock.Compare.Proper ys →
      List.length (LoopLock.Compare.firstBits xs ys) ≤
          LoopLock.Compare.bitSize (LoopLock.Compare.maxN (LoopLock.Compare.size xs + LoopLock.Compare.size ys)) ∧
        List.length (LoopLock.Compare.nextBits xs ys) ≤
          LoopLock.Compare.bitSize (LoopLock.Compare.maxN (LoopLock.Compare.size xs + LoopLock.Compare.size ys))
~~~

### LoopLock.Compare.exact_jump

~~~lean
@LoopLock.Compare.exact_jump : ∀ {n u : Int} {vs : List Int} {es : List LoopLock.Slot} {cap : Nat},
  LoopLock.Graph vs es cap →
    LoopLock.side vs cap + 1 < n →
      2 ≤ vs.length →
        (u, u) ∈ LoopLock.slots vs es cap →
          ∀ (r : LoopLock.Reachable n (LoopLock.graphBoard n vs es cap))
            (l : LoopLock.Legal n [LoopLock.Step.V (LoopLock.Sharp.privateCol (LoopLock.slots vs es cap) u) Bool.true]),
            let P := LoopLock.graphBoard n vs es cap;
            let s := LoopLock.Step.V (LoopLock.Sharp.privateCol (LoopLock.slots vs es cap) u) Bool.true;
            let d := LoopLock.distance n P r;
            let k := LoopLock.distance n (LoopLock.Compare.after n P s) ⋯;
            (LoopLock.Compare.GoodFirst vs es u → k + 1 = d) ∧ (¬LoopLock.Compare.GoodFirst vs es u → k = d + 1)
~~~

### LoopLock.Compare.packed_adjacent

~~~lean
@LoopLock.Compare.packed_adjacent : ∀ {xs ys : List LoopLock.SAT.Raw} (p : LoopLock.Compare.Proper xs)
  (q : LoopLock.Compare.Proper ys),
  let d := LoopLock.Compare.measure (LoopLock.SAT.unpack (LoopLock.Compare.firstBits xs ys)) ⋯;
  let k := LoopLock.Compare.measure (LoopLock.SAT.unpack (LoopLock.Compare.nextBits xs ys)) ⋯;
  (k + 1 = d ↔ LoopLock.Compare.uCount ys ≤ LoopLock.Compare.uCount xs) ∧
    (k = d + 1 ↔ LoopLock.Compare.uCount xs < LoopLock.Compare.uCount ys)
~~~

### LoopLock.Compare.packed_count

~~~lean
@LoopLock.Compare.packed_count : ∀ {xs : List LoopLock.SAT.Raw} (p : LoopLock.Compare.Proper xs),
  ↑(LoopLock.Compare.measure (LoopLock.SAT.unpack (LoopLock.Compare.countBits xs)) ⋯) =
    10 * ↑(LoopLock.Compare.stack xs).vs.length + 2 * ↑xs.length + 2 * ↑(LoopLock.Compare.uCount xs)
~~~

### LoopLock.Compare.packed_first

~~~lean
@LoopLock.Compare.packed_first : ∀ {xs ys : List LoopLock.SAT.Raw},
  LoopLock.Compare.Proper xs →
    LoopLock.Compare.Proper ys →
      let z := LoopLock.SAT.unpack (LoopLock.Compare.firstBits xs ys);
      LoopLock.Sharp.starts z.n z.position (LoopLock.Sharp.first z.word) ↔
        LoopLock.Compare.uCount ys ≤ LoopLock.Compare.uCount xs
~~~

### LoopLock.Compare.private_first

~~~lean
@LoopLock.Compare.private_first : ∀ {n u : Int} {vs : List Int} {es : List LoopLock.Slot} {cap : Nat},
  LoopLock.Graph vs es cap →
    LoopLock.side vs cap + 1 < n →
      2 ≤ vs.length →
        (u, u) ∈ LoopLock.slots vs es cap →
          (LoopLock.Sharp.starts n (LoopLock.graphBoard n vs es cap)
              (LoopLock.Step.V (LoopLock.Sharp.privateCol (LoopLock.slots vs es cap) u) Bool.true) ↔
            LoopLock.Compare.GoodFirst vs es u)
~~~

### LoopLock.Counting.exact_cardinality

~~~lean
@LoopLock.Counting.exact_cardinality : ∀ {n : Int} {vs : List Int} {es : List LoopLock.Slot} {cap : Nat},
  LoopLock.Graph vs es cap →
    LoopLock.side vs cap ≤ n →
      2 ≤ vs.length →
        LoopLock.Normal.Private vs es cap →
          ∃ a,
            LoopLock.Counting.Counts (LoopLock.Counting.Best vs es) a ∧
              ∀ (k : Nat),
                LoopLock.Counting.Counts (LoopLock.Optimal n (LoopLock.graphBoard n vs es cap)) k ↔
                  k = a * LoopLock.Counting.multiplier vs.length cap (LoopLock.pc vs es)
~~~

### LoopLock.Counting.packed_count

~~~lean
@LoopLock.Counting.packed_count : ∀ {vs : List Int} {es : List LoopLock.Slot} {p q a b : Int} {m : Nat},
  LoopLock.Counting.Ends vs es a b p q →
    LoopLock.Counting.Counts (LoopLock.Counting.Between vs es a b) m →
      let data := LoopLock.Counting.bundleBits vs es a b p q [];
      let z := LoopLock.SAT.unpack data;
      List.length data ≤ LoopLock.Compare.bitSize (LoopLock.Counting.boardSize vs) ∧
        LoopLock.Reachable z.n z.position ∧
          LoopLock.Counting.Counts (LoopLock.Counting.Short z.n z.position z.threshold)
            (m * LoopLock.Counting.factor vs)
~~~

### LoopLock.Counting.packed_known

~~~lean
@LoopLock.Counting.packed_known : ∀ {vs xs : List Int} {es : List LoopLock.Slot} {p q a b : Int} {m : Nat},
  LoopLock.Counting.Ends vs es a b p q →
    LoopLock.Counting.Between vs es a b xs →
      LoopLock.Counting.Counts (LoopLock.Counting.Between vs es a b) m →
        let data := LoopLock.Counting.bundleBits vs es a b p q (LoopLock.Counting.supplied vs es a b p q xs);
        let z := LoopLock.SAT.unpack data;
        List.length data ≤ LoopLock.Compare.bitSize (LoopLock.Counting.boardSize vs) ∧
          LoopLock.Optimal z.n z.position z.word ∧
            ↑(List.length z.word) = z.threshold ∧
              LoopLock.Counting.Counts (LoopLock.Optimal z.n z.position) (m * LoopLock.Counting.factor vs) ∧
                LoopLock.Counting.Counts (LoopLock.Counting.Short z.n z.position z.threshold)
                  (m * LoopLock.Counting.factor vs)
~~~

### LoopLock.Counting.solution_count

~~~lean
@LoopLock.Counting.solution_count : ∀ {n : Int} {vs : List Int} {es : List LoopLock.Slot} {cap a : Nat},
  LoopLock.Graph vs es cap →
    LoopLock.side vs cap ≤ n →
      2 ≤ vs.length →
        LoopLock.Normal.Private vs es cap →
          LoopLock.Counting.Counts (LoopLock.Counting.Best vs es) a →
            LoopLock.Counting.Counts (LoopLock.Optimal n (LoopLock.graphBoard n vs es cap))
              (a *
                (LoopLock.Counting.fact cap ^ (vs.length + 2) *
                    LoopLock.Counting.fact (2 * cap - 2) ^ (vs.length - LoopLock.pc vs es) *
                  LoopLock.Counting.fact (2 * cap) ^ (LoopLock.pc vs es - 1)))
~~~

### LoopLock.Normal.all_first

~~~lean
@LoopLock.Normal.all_first : ∀ {n : Int} {vs : List Int} {es : List LoopLock.Slot} {cap : Nat},
  LoopLock.Graph vs es cap →
    LoopLock.side vs cap ≤ n →
      2 ≤ vs.length →
        LoopLock.Normal.Private vs es cap →
          ∀ (s : LoopLock.Step),
            LoopLock.Sharp.starts n (LoopLock.graphBoard n vs es cap) s ↔
              ∃ u c,
                0 ≤ c ∧
                  c < n ∧
                    s = LoopLock.Step.V c Bool.true ∧
                      LoopLock.Compare.GoodFirst vs es u ∧ LoopLock.vec n (LoopLock.slots vs es cap) u c = 1
~~~

### LoopLock.Normal.canonical_solution

~~~lean
@LoopLock.Normal.canonical_solution : ∀ {n : Int} {vs : List Int} {es : List LoopLock.Slot} {cap : Nat}
  {w : LoopLock.Word},
  LoopLock.Graph vs es cap →
    LoopLock.side vs cap ≤ n →
      2 ≤ vs.length →
        LoopLock.Normal.Private vs es cap →
          (LoopLock.Optimal n (LoopLock.graphBoard n vs es cap) w ↔
            LoopLock.Normal.NormalWord n vs es cap (LoopLock.undo w))
~~~

### LoopLock.Normal.wide_net

~~~lean
@LoopLock.Normal.wide_net : ∀ {n t : Int} {rows cols : List Int} {x : Int → Int → Int} {w : LoopLock.Word},
  ↑(List.length w) < n →
    2 ≤ n →
      2 ≤ rows.length →
        cols.length ≤ rows.length →
          LoopLock.Layout n t rows cols x →
            LoopLock.distinct rows →
              LoopLock.Realizes n rows x w → ∀ (r : Int), 0 ≤ r → r < n → LoopLock.vx n r w = if r ∈ rows then 1 else 0
~~~

### LoopLock.Paper.tiny_card

~~~lean
LoopLock.Paper.tiny_card : LoopLock.Counting.Counts (LoopLock.Optimal 13 LoopLock.Paper.tinyBoard) 64
~~~

### LoopLock.Query.fixed_size

~~~lean
@LoopLock.Query.fixed_size : ∀ {α : Type} {t : LoopLock.Query.Tree α} {b d : Nat},
  LoopLock.Query.Bounded b d t →
    ∀ (f : α → Bool),
      List.length (LoopLock.Query.fixedInstance t f) ≤
        LoopLock.Compare.bitSize (LoopLock.Compare.maxN (2 * LoopLock.Query.batchBound b d))
~~~

### LoopLock.Query.oracle_bit

~~~lean
@LoopLock.Query.oracle_bit : ∀ {α : Type} {b d : Nat} {t : LoopLock.Query.Tree α} (h : LoopLock.Query.Bounded b d t)
  (f : α → Bool),
  LoopLock.Compare.measure (LoopLock.SAT.unpack (LoopLock.Query.bitInstance t f)) ⋯ % 4 =
    if f (LoopLock.Query.answer t) = Bool.true then 2 else 0
~~~

### LoopLock.Query.oracle_first

~~~lean
@LoopLock.Query.oracle_first : ∀ {α : Type} {b d : Nat} {t : LoopLock.Query.Tree α},
  LoopLock.Query.Bounded b d t →
    ∀ (f : α → Bool),
      let z := LoopLock.SAT.unpack (LoopLock.Query.firstInstance t f);
      LoopLock.Sharp.starts z.n z.position (LoopLock.Sharp.first z.word) ↔ f (LoopLock.Query.answer t) = Bool.true
~~~

### LoopLock.Query.oracle_fixed

~~~lean
@LoopLock.Query.oracle_fixed : ∀ {α : Type} {t : LoopLock.Query.Tree α} {b d : Nat},
  LoopLock.Query.Bounded b d t →
    ∀ (f : α → Bool),
      let z := LoopLock.SAT.unpack (LoopLock.Query.fixedInstance t f);
      z.word = [] ∧
        LoopLock.Reachable z.n z.position ∧
          (LoopLock.Sharp.starts z.n z.position (LoopLock.Step.V 0 Bool.true) ↔ f (LoopLock.Query.answer t) = Bool.true)
~~~

### LoopLock.Query.oracle_neighbor

~~~lean
@LoopLock.Query.oracle_neighbor : ∀ {α : Type} {b d : Nat} {t : LoopLock.Query.Tree α}
  (h : LoopLock.Query.Bounded b d t) (f : α → Bool),
  let z := LoopLock.Compare.measure (LoopLock.SAT.unpack (LoopLock.Query.firstInstance t f)) ⋯;
  let y := LoopLock.Compare.measure (LoopLock.SAT.unpack (LoopLock.Query.neighborInstance t f)) ⋯;
  (y + 1 = z ↔ f (LoopLock.Query.answer t) = Bool.true) ∧ (y = z + 1 ↔ f (LoopLock.Query.answer t) = Bool.false)
~~~

### LoopLock.Query.oracle_twin

~~~lean
@LoopLock.Query.oracle_twin : ∀ {α : Type} {b d : Nat} {t : LoopLock.Query.Tree α},
  LoopLock.Query.Bounded b d t →
    ∀ (f : α → Bool),
      let z := LoopLock.SAT.unpack (LoopLock.Query.twinInstance t f);
      LoopLock.Reachable z.n z.position ∧
        LoopLock.Legal z.n z.word ∧
          ∃ i j,
            i ≠ j ∧
              z.word = [LoopLock.Step.V i Bool.true, LoopLock.Step.V j Bool.true] ∧
                (LoopLock.Sharp.starts z.n z.position (LoopLock.Step.V i Bool.true) ↔
                    f (LoopLock.Query.answer t) = Bool.true) ∧
                  (LoopLock.Sharp.starts z.n z.position (LoopLock.Step.V j Bool.true) ↔
                    f (LoopLock.Query.answer t) = Bool.false)
~~~

### LoopLock.Query.twin_size

~~~lean
@LoopLock.Query.twin_size : ∀ {α : Type} {b d : Nat} {t : LoopLock.Query.Tree α},
  LoopLock.Query.Bounded b d t →
    ∀ (f : α → Bool),
      List.length (LoopLock.Query.twinInstance t f) ≤
        LoopLock.Compare.bitSize (LoopLock.Compare.maxN (2 * LoopLock.Query.batchBound b d + 1))
~~~

### LoopLock.Query.value_recovers

~~~lean
@LoopLock.Query.value_recovers : ∀ {α : Type} {b d : Nat} {t : LoopLock.Query.Tree α}
  (h : LoopLock.Query.Bounded b d t),
  LoopLock.Query.recover t (LoopLock.Compare.measure (LoopLock.SAT.unpack (LoopLock.Query.valueInstance t)) ⋯) =
    Option.some (LoopLock.Query.answer t)
~~~

### LoopLock.SAT.distance_formula

~~~lean
@LoopLock.SAT.distance_formula : ∀ {cs : LoopLock.SAT.Raw} (h : LoopLock.SAT.Three cs),
  (↑(LoopLock.distance (LoopLock.SAT.sideN cs) (LoopLock.SAT.boardP cs) ⋯) = LoopLock.SAT.cutoff cs ↔
      LoopLock.SAT.RawSat cs) ∧
    (↑(LoopLock.distance (LoopLock.SAT.sideN cs) (LoopLock.SAT.boardP cs) ⋯) = LoopLock.SAT.cutoff cs + 2 ↔
      ¬LoopLock.SAT.RawSat cs)
~~~

### LoopLock.SAT.sat_sound

~~~lean
@LoopLock.SAT.sat_sound : ∀ {f : LoopLock.SAT.Formula} {xs : List LoopLock.SAT.Node},
  LoopLock.Network.Enumeration (LoopLock.SAT.live f) xs →
    LoopLock.Hamiltonian (LoopLock.Network.nodes (LoopLock.Network.expand xs))
        (LoopLock.Network.edges (LoopLock.Network.expand xs) (LoopLock.Network.wire (LoopLock.SAT.arc f))) →
      LoopLock.SAT.Sat f
~~~

### LoopLock.Sharp.packed_first

~~~lean
@LoopLock.Sharp.packed_first : ∀ {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    let z := LoopLock.SAT.unpack (LoopLock.Sharp.pack cs);
    LoopLock.Sharp.starts z.n z.position (LoopLock.Sharp.first z.word) ↔ ¬LoopLock.SAT.RawSat cs
~~~

### LoopLock.Sharp.packed_optimal

~~~lean
@LoopLock.Sharp.packed_optimal : ∀ {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    let z := LoopLock.SAT.unpack (LoopLock.Sharp.pack cs);
    LoopLock.Optimal z.n z.position z.word ↔ ¬LoopLock.SAT.RawSat cs
~~~

### LoopLock.Sharp.packed_promise

~~~lean
@LoopLock.Sharp.packed_promise : ∀ {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    let z := LoopLock.SAT.unpack (LoopLock.Sharp.pack cs);
    LoopLock.Sharp.ProperGeodesic z.n z.word ∧
      LoopLock.Legal z.n z.word ∧
        LoopLock.Solves z.n z.position z.word ∧
          ↑(List.length z.word) = z.threshold + 2 ∧
            (LoopLock.AtMost z.n z.position z.threshold ∨ LoopLock.Optimal z.n z.position z.word)
~~~

### LoopLock.Sparse.distance_formula

~~~lean
@LoopLock.Sparse.distance_formula : ∀ {cs : LoopLock.SAT.Raw} (h : LoopLock.SAT.Three cs),
  (↑(LoopLock.distance (LoopLock.Sparse.sideN cs) (LoopLock.Sparse.boardP cs) ⋯) = LoopLock.Sparse.cutoff cs ↔
      LoopLock.SAT.RawSat cs) ∧
    (↑(LoopLock.distance (LoopLock.Sparse.sideN cs) (LoopLock.Sparse.boardP cs) ⋯) = LoopLock.Sparse.cutoff cs + 2 ↔
      ¬LoopLock.SAT.RawSat cs)
~~~

### LoopLock.SumGraph.exact_pair

~~~lean
@LoopLock.SumGraph.exact_pair : ∀ {xs ys : LoopLock.SAT.Raw} (h : LoopLock.SAT.Three xs) (k : LoopLock.SAT.Three ys),
  ↑(LoopLock.distance (LoopLock.SumGraph.pairN xs ys) (LoopLock.SumGraph.pairP xs ys) ⋯) =
      LoopLock.SumGraph.pairK xs ys ↔
    LoopLock.SAT.RawSat xs ∧ ¬LoopLock.SAT.RawSat ys
~~~

### LoopLock.SumGraph.packed_pair

~~~lean
@LoopLock.SumGraph.packed_pair : ∀ {xs ys : LoopLock.SAT.Raw} (h : LoopLock.SAT.Three xs) (k : LoopLock.SAT.Three ys),
  ↑(LoopLock.Compare.measure (LoopLock.SAT.unpack (LoopLock.SumGraph.pairBits xs ys)) ⋯) =
      (LoopLock.SAT.unpack (LoopLock.SumGraph.pairBits xs ys)).threshold ↔
    LoopLock.SAT.RawSat xs ∧ ¬LoopLock.SAT.RawSat ys
~~~

### LoopLock.Tours.gap_672

~~~lean
@LoopLock.Tours.gap_672 : ∀ {vs : List Int} {es : List LoopLock.Slot} {T a b : Nat} (g : LoopLock.Graph vs es 3),
  3 ≤ vs.length →
    2352 * a < b →
      2688 * (a + b) ≤ vs.length →
        vs.length ≤ T →
          T < 2 * vs.length →
            let n := LoopLock.side vs 3;
            let d := LoopLock.distance n (LoopLock.graphBoard n vs es 3) ⋯;
            let k := LoopLock.Tours.cut vs T;
            n = 9 * ↑vs.length + 1 ∧
              ↑k < n ∧
                7 * vs.length + 2 ≤ k ∧
                  (LoopLock.Tours.opt vs es ≤ T → d ≤ k) ∧
                    (LoopLock.Tours.num 672 a b * T < LoopLock.Tours.den 672 b * LoopLock.Tours.opt vs es →
                        (a + b) * k < b * d) ∧
                      0 < LoopLock.Tours.den 672 b ∧ 672 * LoopLock.Tours.num 672 a b < 673 * LoopLock.Tours.den 672 b
~~~

### LoopLock.Tours.path_cover_identity

~~~lean
@LoopLock.Tours.path_cover_identity : ∀ {vs : List Int} {es : List LoopLock.Slot},
  LoopLock.distinct vs → 0 < vs.length → LoopLock.pc vs es = Max.max 1 (LoopLock.Tours.opt vs es - vs.length)
~~~

### LoopLock.Tours.transfer

~~~lean
@LoopLock.Tours.transfer : ∀ {vs : List Int} {es : List LoopLock.Slot} {n : Int} {w : LoopLock.Word} {R a b : Nat}
  (g : LoopLock.Graph vs es 3) (board : LoopLock.side vs 3 ≤ n),
  3 ≤ vs.length →
    0 < R →
      7 * (R * a) < 2 * b →
        4 * (R * (a + b)) ≤ vs.length →
          LoopLock.Legal n w →
            LoopLock.Solves n (LoopLock.graphBoard n vs es 3) w →
              b * List.length w ≤ (a + b) * LoopLock.distance n (LoopLock.graphBoard n vs es 3) ⋯ →
                let pi := LoopLock.graphReadSolution n vs 3 w;
                LoopLock.Order vs pi ∧
                  LoopLock.Tours.den R b * LoopLock.Tours.cost es pi ≤
                      LoopLock.Tours.num R a b * LoopLock.Tours.opt vs es ∧
                    0 < LoopLock.Tours.den R b ∧ R * LoopLock.Tours.num R a b < (R + 1) * LoopLock.Tours.den R b
~~~

### LoopLock.Tours.transfer_gap

~~~lean
@LoopLock.Tours.transfer_gap : ∀ {vs : List Int} {es : List LoopLock.Slot} {n : Int} {T R a b : Nat}
  (g : LoopLock.Graph vs es 3) (board : LoopLock.side vs 3 ≤ n),
  3 ≤ vs.length →
    0 < R →
      7 * (R * a) < 2 * b →
        4 * (R * (a + b)) ≤ vs.length →
          vs.length ≤ T →
            T < 2 * vs.length →
              let d := LoopLock.distance n (LoopLock.graphBoard n vs es 3) ⋯;
              let k := LoopLock.Tours.cut vs T;
              ↑k < n ∧
                7 * vs.length + 2 ≤ k ∧
                  (LoopLock.Tours.opt vs es ≤ T → d ≤ k) ∧
                    (LoopLock.Tours.num R a b * T < LoopLock.Tours.den R b * LoopLock.Tours.opt vs es →
                        (a + b) * k < b * d) ∧
                      0 < LoopLock.Tours.den R b ∧ R * LoopLock.Tours.num R a b < (R + 1) * LoopLock.Tours.den R b
~~~

### LoopLock.graphReadSolution_spec

~~~lean
@LoopLock.graphReadSolution_spec : ∀ {n : Int} {vs : List Int} {es : List LoopLock.Slot} {cap : Nat}
  {w : LoopLock.Word},
  LoopLock.Graph vs es cap →
    LoopLock.side vs cap ≤ n →
      LoopLock.Legal n w →
        LoopLock.Solves n (LoopLock.graphBoard n vs es cap) w →
          let pi := LoopLock.graphReadSolution n vs cap w;
          LoopLock.Order vs pi ∧ LoopLock.charge vs.length cap (LoopLock.pieces es pi) ≤ ↑(List.length w)
~~~

### LoopLock.graph_distance

~~~lean
@LoopLock.graph_distance : ∀ {n : Int} {vs : List Int} {es : List LoopLock.Slot} {cap : Nat}
  (g : LoopLock.Graph vs es cap) (h : LoopLock.side vs cap ≤ n),
  ↑(LoopLock.distance n (LoopLock.graphBoard n vs es cap) ⋯) = (3 * ↑cap - 2) * ↑vs.length + 2 * ↑(LoopLock.pc vs es)
~~~

## transport

### SlideCore.local_transport

~~~lean
SlideCore.local_transport : SlideCore.BlankJump 2992 ∧ SlideCore.DoubleSwap 2992
~~~

## uncertain

### LoopLock.Family.Net.closed_forms

~~~lean
@LoopLock.Family.Net.closed_forms : ∀ {I : Type} {G : LoopLock.Family.Net I},
  G.Sound →
    ∀ (x : I → Bool),
      G.H + 7 * G.ids.length = 8 * G.vs.length ∧
        G.wideSide = 48 * ↑G.vs.length - 42 * ↑G.ids.length + 1 ∧
          G.K = 6 * ↑G.vs.length + 4 * ↑(G.edges x).length - 5 * ↑G.ids.length + 2
~~~

### LoopLock.Family.Net.signed_travel

~~~lean
@LoopLock.Family.Net.signed_travel : ∀ {I : Type} {G : LoopLock.Family.Net I} {n : Int},
  G.Sound →
    (∀ (i : I), G.dest i Bool.false ≠ G.dest i Bool.true) →
      ∀ (x : I → Bool),
        ↑G.size ≤ n →
          ∀ (pi : List Int),
            LoopLock.travel n (G.signedVec x n) LoopLock.zeroVec pi =
              LoopLock.travel n (LoopLock.vec n (G.tabs x)) LoopLock.zeroVec pi
~~~

### LoopLock.Family.Net.wideHamming

~~~lean
@LoopLock.Family.Net.wideHamming : ∀ {I : Type} {G : LoopLock.Family.Net I} {x y : I → Bool},
  G.Sound →
    G.light →
      (∀ (i : I), G.dest i Bool.false ≠ G.dest i Bool.true) →
        ∀ {A B : LoopLock.Board},
          LoopLock.Choice.Table G.wideSide (G.wideBoard x) A →
            LoopLock.Choice.Table G.wideSide (G.wideBoard y) B →
              LoopLock.ThreeWay.differences G.wideSide A B = 3 * LoopLock.ThreeWay.ham G.ids x y
~~~

### LoopLock.Family.Net.wideHigh

~~~lean
@LoopLock.Family.Net.wideHigh : ∀ {I : Type} {G : LoopLock.Family.Net I},
  G.Sound →
    G.light →
      (∀ (i : I), G.dest i Bool.false ≠ G.dest i Bool.true) →
        ∀ (x : I → Bool),
          ¬LoopLock.Hamiltonian G.vs (G.edges x) → LoopLock.Family.Net.Takes G.wideSide (G.wideBoard x) (G.K + 2)
~~~

### LoopLock.Family.Net.wideLow

~~~lean
@LoopLock.Family.Net.wideLow : ∀ {I : Type} {G : LoopLock.Family.Net I},
  G.Sound →
    G.light →
      (∀ (i : I), G.dest i Bool.false ≠ G.dest i Bool.true) →
        ∀ (x : I → Bool),
          LoopLock.Hamiltonian G.vs (G.edges x) → LoopLock.Family.Net.Takes G.wideSide (G.wideBoard x) G.K
~~~

### LoopLock.Family.Net.widePrepared

~~~lean
@LoopLock.Family.Net.widePrepared : ∀ {I : Type} {G : LoopLock.Family.Net I},
  G.Sound →
    G.light →
      (∀ (i : I), G.dest i Bool.false ≠ G.dest i Bool.true) →
        ∃ ρ c, LoopLock.ThreeWay.Spec G.wideSide G.wideRows (LoopLock.indices G.size) ρ c G.widePaint
~~~

### LoopLock.Family.Net.wideRead_short

~~~lean
@LoopLock.Family.Net.wideRead_short : ∀ {I : Type} {G : LoopLock.Family.Net I},
  G.Sound →
    G.light →
      (∀ (i : I), G.dest i Bool.false ≠ G.dest i Bool.true) →
        ∀ (x : I → Bool) {w : LoopLock.Word},
          LoopLock.Legal G.wideSide w →
            LoopLock.Reaches G.wideSide (G.wideBoard x) w →
              ↑(List.length w) < G.K + 2 → G.K ≤ ↑(List.length w) ∧ LoopLock.Hamiltonian G.vs (G.edges x)
~~~

### LoopLock.Family.Net.wideRoute_ok

~~~lean
@LoopLock.Family.Net.wideRoute_ok : ∀ {I : Type} {G : LoopLock.Family.Net I},
  G.Sound →
    G.light →
      (∀ (i : I), G.dest i Bool.false ≠ G.dest i Bool.true) →
        ∀ (x : I → Bool) {pi : List Int},
          LoopLock.Order G.vs pi →
            LoopLock.Legal G.wideSide (G.wideEmit x pi) ∧
              LoopLock.Reaches G.wideSide (G.wideBoard x) (G.wideEmit x pi) ∧
                ↑(List.length (G.wideEmit x pi)) = ↑G.H + 2 * G.absolute + 2 * ↑(LoopLock.pieces (G.edges x) pi)
~~~

### LoopLock.Family.Net.wideSlide

~~~lean
@LoopLock.Family.Net.wideSlide : ∀ {I : Type} {G : LoopLock.Family.Net I},
  G.Sound →
    G.light →
      (∀ (i : I), G.dest i Bool.false ≠ G.dest i Bool.true) →
        ∀ (x : I → Bool) {pi : List Int},
          LoopLock.Order G.vs pi →
            let w := LoopLock.undo (G.wideEmit x pi);
            LoopLock.Legal G.wideSide w ∧
              LoopLock.Solves G.wideSide (G.wideBoard x) w ∧
                ↑(List.length w) + 2 = G.K + 2 * ↑(LoopLock.pieces (G.edges x) pi)
~~~

### LoopLock.Odd.count_bound

~~~lean
@LoopLock.Odd.count_bound : ∀ {n : Int} {U V : LoopLock.Board},
  0 < n →
    n % 2 = 1 →
      LoopLock.BoardPerm n U →
        LoopLock.BoardPerm n V →
          (∀ (A : LoopLock.Board), LoopLock.Choice.Both n U V A → LoopLock.Odd.Possible n A) →
            ∃ m,
              3 * m ≤ LoopLock.ThreeWay.differences n U V ∧ PuzzleLogic.Number (LoopLock.Odd.Completions n U V) (2 ^ m)
~~~

### LoopLock.Odd.minimum

~~~lean
@LoopLock.Odd.minimum : ∀ {n : Int} {U V : LoopLock.Board},
  0 < n →
    n % 2 = 1 →
      LoopLock.BoardPerm n U →
        LoopLock.BoardPerm n V →
          (∀ (A : LoopLock.Board), LoopLock.Choice.Both n U V A → LoopLock.Odd.Possible n A) →
            ∀ {k : Nat},
              PuzzleLogic.Number (LoopLock.Odd.Completions n U V) (2 ^ k) → 3 * k ≤ LoopLock.ThreeWay.differences n U V
~~~

### LoopLock.Odd.pair_minimum

~~~lean
@LoopLock.Odd.pair_minimum : ∀ {n : Int} {U V : LoopLock.Board} {p : LoopLock.Cell},
  0 < n →
    n % 2 = 1 →
      LoopLock.Odd.Possible n U →
        LoopLock.Odd.Possible n V → LoopLock.inside n p → U p ≠ V p → 3 ≤ LoopLock.ThreeWay.differences n U V
~~~

### LoopLock.Quant.Guard.bad_bijection

~~~lean
LoopLock.Quant.Guard.bad_bijection : ∀ (cs : LoopLock.SAT.Raw) (q r : Nat),
  (∀ (x : LoopLock.Quant.Guard.Bad cs q), LoopLock.Quant.Guard.dropTags cs (LoopLock.Quant.Guard.addTags cs r x) = x) ∧
    ∀ (y : LoopLock.Quant.Guard.Bad (LoopLock.Quant.Guard.wrap cs q r) (LoopLock.Quant.Guard.width q r)),
      LoopLock.Quant.Guard.addTags cs r (LoopLock.Quant.Guard.dropTags cs y) = y
~~~

### LoopLock.Quant.Guard.bad_isometry

~~~lean
@LoopLock.Quant.Guard.bad_isometry : ∀ {q : Nat} (cs : LoopLock.SAT.Raw) (r : Nat)
  (x z : LoopLock.Quant.Guard.Bad cs q),
  LoopLock.Quant.Guard.hamming (LoopLock.Quant.Guard.addTags cs r x).val (LoopLock.Quant.Guard.addTags cs r z).val =
    LoopLock.Quant.Guard.hamming x.val z.val
~~~

### LoopLock.Quant.Guard.ball_sharp

~~~lean
LoopLock.Quant.Guard.ball_sharp : ∀ (q r : Nat) (b : Bool),
  ∃ y, (LoopLock.Quant.Guard.hamming y fun x => b) = r ∧ ¬LoopLock.Quant.Accept (LoopLock.Quant.Guard.wrap [[]] q r) y
~~~

### LoopLock.Quant.Guard.ball_witness

~~~lean
@LoopLock.Quant.Guard.ball_witness : ∀ {q r : Nat} (cs : LoopLock.SAT.Raw)
  (y : LoopLock.Quant.Guard.Word (LoopLock.Quant.Guard.width q r)) (b : Bool),
  (LoopLock.Quant.Guard.hamming y fun x => b) < r →
    (∀ (j : Fin (LoopLock.Quant.Guard.width q r)), LoopLock.Quant.Guard.freeWitness cs y ↑↑j = y j) ∧
      LoopLock.Quant.Valid (LoopLock.Quant.Guard.wrap cs q r) (LoopLock.Quant.Guard.freeWitness cs y)
~~~

### LoopLock.Quant.Guard.endpoint

~~~lean
LoopLock.Quant.Guard.endpoint : ∀ (cs : LoopLock.SAT.Raw) (q r : Nat),
  1 ≤ r → ∀ (b : Bool), LoopLock.Quant.Accept (LoopLock.Quant.Guard.wrap cs q r) fun x => b
~~~

### LoopLock.Quant.Guard.forall_iff

~~~lean
LoopLock.Quant.Guard.forall_iff : ∀ (cs : LoopLock.SAT.Raw) (q r : Nat),
  (∀ (y : LoopLock.Quant.Guard.Word (LoopLock.Quant.Guard.width q r)),
      LoopLock.Quant.Accept (LoopLock.Quant.Guard.wrap cs q r) y) ↔
    ∀ (x : LoopLock.Quant.Guard.Word q), LoopLock.Quant.Accept cs x
~~~

### LoopLock.Quant.Guard.graph_match

~~~lean
LoopLock.Quant.Guard.graph_match : ∀ (cs : LoopLock.SAT.Raw) (q r : Nat),
  (∀ (y : LoopLock.Quant.Guard.Word (LoopLock.Quant.Guard.width q r)),
      LoopLock.Hamiltonian (LoopLock.Quant.net (LoopLock.Quant.Guard.wrap cs q r) (LoopLock.Quant.Guard.width q r)).vs
        ((LoopLock.Quant.net (LoopLock.Quant.Guard.wrap cs q r) (LoopLock.Quant.Guard.width q r)).edges y)) ↔
    ∀ (x : LoopLock.Quant.Guard.Word q), LoopLock.Quant.Accept cs x
~~~

### LoopLock.Quant.Guard.growth

~~~lean
LoopLock.Quant.Guard.growth : ∀ (q r : Nat) {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    (LoopLock.Quant.net (LoopLock.Quant.Guard.wrap cs q r) (LoopLock.Quant.Guard.width q r)).vs.length =
      (LoopLock.Quant.net cs q).vs.length + 108 * List.length cs + 390 * r + 66
~~~

### LoopLock.Quant.Middle.accepts

~~~lean
@LoopLock.Quant.Middle.accepts : ∀ {q d : Nat} (cs : LoopLock.SAT.Raw),
  1 ≤ d →
    ∀ (y : LoopLock.Quant.Guard.Word (LoopLock.Quant.Middle.dim q d)),
      LoopLock.Quant.Accept (LoopLock.Quant.Middle.wrap cs q d) y ↔
        LoopLock.Quant.Middle.Matches y → LoopLock.Quant.Accept cs (LoopLock.Quant.Middle.read y)
~~~

### LoopLock.Quant.Middle.automatic

~~~lean
@LoopLock.Quant.Middle.automatic : ∀ {q d : Nat} (cs : LoopLock.SAT.Raw),
  1 ≤ d →
    ∀ (y : LoopLock.Quant.Guard.Word (LoopLock.Quant.Middle.dim q d)),
      ¬LoopLock.Quant.Middle.Matches y →
        (∀ (i : Fin (LoopLock.Quant.Middle.dim q d)), LoopLock.Quant.Middle.freeWitness cs y ↑↑i = y i) ∧
          LoopLock.Quant.Valid (LoopLock.Quant.Middle.wrap cs q d) (LoopLock.Quant.Middle.freeWitness cs y)
~~~

### LoopLock.Quant.Middle.bad_bijection

~~~lean
@LoopLock.Quant.Middle.bad_bijection : ∀ {d : Nat} (cs : LoopLock.SAT.Raw) (q : Nat) (hd : 1 ≤ d),
  (∀ (x : LoopLock.Quant.Guard.Bad cs q), LoopLock.Quant.Middle.drop cs hd (LoopLock.Quant.Middle.add cs hd x) = x) ∧
    ∀ (y : LoopLock.Quant.Guard.Bad (LoopLock.Quant.Middle.wrap cs q d) (LoopLock.Quant.Middle.dim q d)),
      LoopLock.Quant.Middle.add cs hd (LoopLock.Quant.Middle.drop cs hd y) = y
~~~

### LoopLock.Quant.Middle.bad_count

~~~lean
@LoopLock.Quant.Middle.bad_count : ∀ {cs : LoopLock.SAT.Raw} {d : Nat},
  LoopLock.SAT.Three cs →
    ∀ (q : Nat),
      1 ≤ d →
        ∀ (m : Nat),
          PuzzleLogic.Number (LoopLock.Quant.Middle.fails cs q d) m ↔
            PuzzleLogic.Number (fun x => ¬LoopLock.Quant.Accept cs x) m
~~~

### LoopLock.Quant.Middle.bypass

~~~lean
@LoopLock.Quant.Middle.bypass : ∀ {cs : LoopLock.SAT.Raw} {q : Nat} {A : LoopLock.Board} {d : Nat},
  LoopLock.SAT.Three cs →
    1 ≤ d →
      ∀ {y : LoopLock.Quant.Guard.Word (LoopLock.Quant.Middle.dim q d)},
        LoopLock.Quant.Shows (LoopLock.Quant.Middle.wrap cs q d) y A →
          ¬LoopLock.Quant.Middle.Matches y →
            LoopLock.Quant.Wins (LoopLock.Quant.Middle.size cs q d) (LoopLock.Quant.Middle.cap cs q d) A
              (LoopLock.Quant.Middle.quick cs y)
~~~

### LoopLock.Quant.Middle.center

~~~lean
@LoopLock.Quant.Middle.center : ∀ {cs : LoopLock.SAT.Raw} {q d : Nat} {A : LoopLock.Board},
  LoopLock.SAT.Three cs →
    1 ≤ d →
      LoopLock.Quant.Middle.outside cs q d A →
        ∀ (b : Bool),
          LoopLock.ThreeWay.differences (LoopLock.Quant.Middle.size cs q d) A (LoopLock.Quant.Middle.view cs q d b) =
            3 * (d * q)
~~~

### LoopLock.Quant.Middle.decision

~~~lean
@LoopLock.Quant.Middle.decision : ∀ {cs : LoopLock.SAT.Raw} {d : Nat},
  LoopLock.SAT.Three cs →
    ∀ (q : Nat),
      1 ≤ d →
        (LoopLock.Tables.Worst (LoopLock.Quant.Middle.size cs q d) (LoopLock.Quant.Middle.view cs q d Bool.false)
            (LoopLock.Quant.Middle.view cs q d Bool.true) (LoopLock.Quant.Middle.cap cs q d) ↔
          ∀ (x : LoopLock.Quant.Guard.Word q), LoopLock.Quant.Accept cs x)
~~~

### LoopLock.Quant.Middle.distance

~~~lean
@LoopLock.Quant.Middle.distance : ∀ {cs : LoopLock.SAT.Raw} {q d : Nat} {A B : LoopLock.Board},
  LoopLock.SAT.Three cs →
    1 ≤ d →
      LoopLock.Quant.Middle.outside cs q d A →
        LoopLock.Quant.Middle.outside cs q d B →
          ¬LoopLock.Choice.Agrees (LoopLock.Quant.Middle.size cs q d) A B →
            6 * d ≤ LoopLock.ThreeWay.differences (LoopLock.Quant.Middle.size cs q d) A B
~~~

### LoopLock.Quant.Middle.easy_away

~~~lean
@LoopLock.Quant.Middle.easy_away : ∀ {q d : Nat} (cs : LoopLock.SAT.Raw),
  1 ≤ d →
    ∀ (y : LoopLock.Quant.Guard.Word (LoopLock.Quant.Middle.dim q d)) (b : Bool),
      (LoopLock.ThreeWay.ham (LoopLock.Quant.ids (LoopLock.Quant.Middle.dim q d)) y fun x => b) ≠ d * q →
        (∀ (i : Fin (LoopLock.Quant.Middle.dim q d)), LoopLock.Quant.Middle.freeWitness cs y ↑↑i = y i) ∧
          LoopLock.Quant.Valid (LoopLock.Quant.Middle.wrap cs q d) (LoopLock.Quant.Middle.freeWitness cs y)
~~~

### LoopLock.Quant.Middle.easy_near

~~~lean
@LoopLock.Quant.Middle.easy_near : ∀ {q d : Nat} (cs : LoopLock.SAT.Raw),
  1 ≤ d →
    ∀ (x : LoopLock.Quant.Guard.Word q) (y : LoopLock.Quant.Guard.Word (LoopLock.Quant.Middle.dim q d)),
      LoopLock.Quant.Middle.pack d x ≠ y →
        LoopLock.ThreeWay.ham (LoopLock.Quant.ids (LoopLock.Quant.Middle.dim q d)) (LoopLock.Quant.Middle.pack d x) y <
            2 * d →
          (∀ (i : Fin (LoopLock.Quant.Middle.dim q d)), LoopLock.Quant.Middle.freeWitness cs y ↑↑i = y i) ∧
            LoopLock.Quant.Valid (LoopLock.Quant.Middle.wrap cs q d) (LoopLock.Quant.Middle.freeWitness cs y)
~~~

### LoopLock.Quant.Middle.endpoints

~~~lean
@LoopLock.Quant.Middle.endpoints : ∀ {cs : LoopLock.SAT.Raw} {q d : Nat},
  LoopLock.SAT.Three cs →
    1 ≤ q →
      1 ≤ d →
        ∀ (b : Bool),
          LoopLock.Tables.Exact (LoopLock.Quant.Middle.size cs q d) (LoopLock.Quant.Middle.view cs q d b)
            (LoopLock.Quant.Middle.cap cs q d)
~~~

### LoopLock.Quant.Middle.finite

~~~lean
@LoopLock.Quant.Middle.finite : ∀ {cs : LoopLock.SAT.Raw} {d : Nat},
  LoopLock.SAT.Three cs →
    ∀ (q : Nat),
      1 ≤ d →
        LoopLock.Quant.allSolvable (LoopLock.Quant.Middle.size cs q d) (LoopLock.Quant.Middle.view cs q d Bool.false)
            (LoopLock.Quant.Middle.view cs q d Bool.true) ∧
          (LoopLock.Quant.WorstFinite (LoopLock.Quant.Middle.size cs q d) (LoopLock.Quant.Middle.view cs q d Bool.false)
              (LoopLock.Quant.Middle.view cs q d Bool.true) (LoopLock.Quant.Middle.cap cs q d) ↔
            ∀ (x : LoopLock.Quant.Guard.Word q), LoopLock.Quant.Accept cs x)
~~~

### LoopLock.Quant.Middle.graph_bound

~~~lean
LoopLock.Quant.Middle.graph_bound : ∀ (q d : Nat) {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    153 * List.length cs + 519 * LoopLock.Quant.Middle.dim q d + 93 ≤
        (LoopLock.Quant.net (LoopLock.Quant.Middle.wrap cs q d) (LoopLock.Quant.Middle.dim q d)).vs.length ∧
      (LoopLock.Quant.net (LoopLock.Quant.Middle.wrap cs q d) (LoopLock.Quant.Middle.dim q d)).vs.length ≤
        216 * List.length cs + 519 * LoopLock.Quant.Middle.dim q d + 93
~~~

### LoopLock.Quant.Middle.ham_pack

~~~lean
@LoopLock.Quant.Middle.ham_pack : ∀ {q : Nat} (d : Nat) (x z : LoopLock.Quant.Guard.Word q),
  LoopLock.ThreeWay.ham (LoopLock.Quant.ids (LoopLock.Quant.Middle.dim q d)) (LoopLock.Quant.Middle.pack d x)
      (LoopLock.Quant.Middle.pack d z) =
    2 * d * LoopLock.ThreeWay.ham (LoopLock.Quant.ids q) x z
~~~

### LoopLock.Quant.Middle.printed_end

~~~lean
@LoopLock.Quant.Middle.printed_end : ∀ {cs : LoopLock.SAT.Raw} {q d : Nat},
  LoopLock.SAT.Three cs →
    1 ≤ q →
      1 ≤ d →
        ∀ (b : Bool),
          LoopLock.Quant.Wins (LoopLock.Quant.Middle.size cs q d) (LoopLock.Quant.Middle.cap cs q d)
            (LoopLock.Quant.Middle.view cs q d b) (LoopLock.Quant.Middle.quick cs fun x => b)
~~~

### LoopLock.Quant.Middle.rare

~~~lean
@LoopLock.Quant.Middle.rare : ∀ {cs : LoopLock.SAT.Raw} {d : Nat},
  LoopLock.SAT.Three cs →
    ∀ (q : Nat),
      1 ≤ d →
        PuzzleLogic.Number (LoopLock.Quant.printed (LoopLock.Quant.Middle.wrap cs q d) (LoopLock.Quant.Middle.dim q d))
            (2 ^ (2 * d * q)) ∧
          ∃ m, m ≤ 2 ^ q ∧ PuzzleLogic.Number (LoopLock.Quant.Middle.fails cs q d) m
~~~

### LoopLock.Quant.Middle.side_estimate

~~~lean
@LoopLock.Quant.Middle.side_estimate : ∀ {cs : LoopLock.SAT.Raw} (q d : Nat),
  LoopLock.SAT.Three cs →
    LoopLock.Quant.Middle.size cs q d ≤ 10368 * ↑(List.length cs) + 24870 * ↑(LoopLock.Quant.Middle.dim q d) + 6481
~~~

### LoopLock.Quant.Program.automatic_ok

~~~lean
@LoopLock.Quant.Program.automatic_ok : ∀ {q d : Nat} {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    1 ≤ d →
      ∀ {y : LoopLock.Quant.Guard.Word (LoopLock.Quant.Middle.dim q d)},
        ¬LoopLock.Quant.Middle.Matches y →
          LoopLock.Quant.Program.LegalLength (LoopLock.Quant.Middle.wrap cs q d) y
            (LoopLock.Quant.Program.automatic cs y) 0
~~~

### LoopLock.Quant.Program.away_ok

~~~lean
@LoopLock.Quant.Program.away_ok : ∀ {q d : Nat} {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    1 ≤ d →
      ∀ {y : LoopLock.Quant.Guard.Word (LoopLock.Quant.Middle.dim q d)} (b : Bool),
        (LoopLock.ThreeWay.ham (LoopLock.Quant.ids (LoopLock.Quant.Middle.dim q d)) y fun x => b) ≠ d * q →
          LoopLock.Quant.Program.LegalLength (LoopLock.Quant.Middle.wrap cs q d) y
            (LoopLock.Quant.Program.automatic cs y) 0
~~~

### LoopLock.Quant.Program.backup_ok

~~~lean
@LoopLock.Quant.Program.backup_ok : ∀ {q : Nat} {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    ∀ (x : Fin q → Bool), LoopLock.Quant.Program.LegalLength cs x (LoopLock.Quant.Program.backup cs x) 2
~~~

### LoopLock.Quant.Program.end_ok

~~~lean
@LoopLock.Quant.Program.end_ok : ∀ {q d : Nat} {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    1 ≤ q →
      1 ≤ d →
        ∀ (b : Bool),
          let y := fun x => b;
          LoopLock.Quant.Program.LegalLength (LoopLock.Quant.Middle.wrap cs q d) y
            (LoopLock.Quant.Program.automatic cs y) 0
~~~

### LoopLock.Quant.Program.via_ok

~~~lean
@LoopLock.Quant.Program.via_ok : ∀ {q : Nat} {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    ∀ (x : Fin q → Bool) (v : Int → Bool),
      (∀ (i : Fin q), v ↑↑i = x i) →
        LoopLock.Quant.Valid cs v → LoopLock.Quant.Program.LegalLength cs x (LoopLock.Quant.Program.via cs x v) 0
~~~

### LoopLock.Quant.accepted

~~~lean
@LoopLock.Quant.accepted : ∀ {cs : LoopLock.SAT.Raw} (q : Nat),
  LoopLock.SAT.Three cs →
    ∀ (m : Nat),
      PuzzleLogic.Number
          (fun l =>
            LoopLock.Quant.printed cs q l ∧
              LoopLock.Quant.pass (LoopLock.Quant.sideN cs q) (LoopLock.Quant.budgetK cs q) l)
          m ↔
        PuzzleLogic.Number (LoopLock.Quant.Accept cs) m
~~~

### LoopLock.Quant.alone

~~~lean
@LoopLock.Quant.alone : ∀ {cs : LoopLock.SAT.Raw} {q : Nat} {A : LoopLock.Board},
  LoopLock.SAT.Three cs → ∀ {x y : Fin q → Bool}, LoopLock.Quant.Shows cs x A → LoopLock.Quant.Shows cs y A → x = y
~~~

### LoopLock.Quant.attained

~~~lean
LoopLock.Quant.attained : ∀ (m q : Nat),
  (∃ cs, LoopLock.SAT.Three cs ∧ List.length cs = m ∧ (LoopLock.Quant.net cs q).vs.length = 45 * m + 87 * q + 27) ∧
    ∃ cs, LoopLock.SAT.Three cs ∧ List.length cs = m ∧ (LoopLock.Quant.net cs q).vs.length = 108 * m + 87 * q + 27
~~~

### LoopLock.Quant.available

~~~lean
@LoopLock.Quant.available : ∀ {cs : LoopLock.SAT.Raw} {A : LoopLock.Board} (q : Nat),
  LoopLock.SAT.Three cs → (LoopLock.Quant.Completion cs q A ↔ ∃ x, LoopLock.Quant.Shows cs x A)
~~~

### LoopLock.Quant.bounds

~~~lean
@LoopLock.Quant.bounds : ∀ {cs : LoopLock.SAT.Raw} (q : Nat),
  LoopLock.SAT.Three cs →
    let G := LoopLock.Quant.net cs q;
    5 ≤ G.wideSide ∧
      G.wideSide % 2 = 1 ∧ G.wideSide ≤ 5184 * (↑(List.length cs) + ↑q) + 2161 ∧ 0 ≤ G.K ∧ G.K + 2 < G.wideSide
~~~

### LoopLock.Quant.census

~~~lean
@LoopLock.Quant.census : ∀ {cs : LoopLock.SAT.Raw} (q : Nat),
  LoopLock.SAT.Three cs → PuzzleLogic.Number (LoopLock.Quant.printed cs q) (2 ^ q)
~~~

### LoopLock.Quant.completed

~~~lean
@LoopLock.Quant.completed : ∀ {cs : LoopLock.SAT.Raw} {q : Nat},
  LoopLock.SAT.Three cs → ∀ (x : Fin q → Bool), LoopLock.Quant.Shows cs x (LoopLock.Quant.table cs q x)
~~~

### LoopLock.Quant.cost_one

~~~lean
@LoopLock.Quant.cost_one : ∀ {q : Nat} (cs : LoopLock.SAT.Raw) (x : Fin q → Bool),
  LoopLock.pc (LoopLock.Quant.net cs q).vs ((LoopLock.Quant.net cs q).edges x) = 1 ↔ LoopLock.Quant.Accept cs x
~~~

### LoopLock.Quant.cost_two

~~~lean
@LoopLock.Quant.cost_two : ∀ {q : Nat} (cs : LoopLock.SAT.Raw) (x : Fin q → Bool),
  LoopLock.pc (LoopLock.Quant.net cs q).vs ((LoopLock.Quant.net cs q).edges x) = 2 ↔ ¬LoopLock.Quant.Accept cs x
~~~

### LoopLock.Quant.cube

~~~lean
@LoopLock.Quant.cube : ∀ {cs : LoopLock.SAT.Raw} (q : Nat),
  LoopLock.SAT.Three cs → PuzzleLogic.Cube (LoopLock.Quant.drawn cs q) (LoopLock.Quant.printed cs q)
~~~

### LoopLock.Quant.decision

~~~lean
@LoopLock.Quant.decision : ∀ {cs : LoopLock.SAT.Raw} (q : Nat),
  LoopLock.SAT.Three cs →
    (LoopLock.Quant.WorstFinite (LoopLock.Quant.sideN cs q) (LoopLock.Quant.table cs q (LoopLock.Choice.off (Fin q)))
        (LoopLock.Quant.table cs q (LoopLock.Choice.on (Fin q))) (LoopLock.Quant.budgetK cs q) ↔
      ∀ (x : Fin q → Bool), LoopLock.Quant.Accept cs x)
~~~

### LoopLock.Quant.edge_size

~~~lean
LoopLock.Quant.edge_size : ∀ (cs : LoopLock.SAT.Raw) (q : Nat),
  LoopLock.Quant.sideN cs q + 42 * ↑q = 48 * ↑(LoopLock.Quant.net cs q).vs.length + 1
~~~

### LoopLock.Quant.enough

~~~lean
@LoopLock.Quant.enough : ∀ {cs : LoopLock.SAT.Raw} {q : Nat} {A : LoopLock.Board},
  LoopLock.SAT.Three cs →
    LoopLock.Quant.Completion cs q A →
      LoopLock.Tables.Within (LoopLock.Quant.sideN cs q) A (LoopLock.Quant.budgetK cs q + 2)
~~~

### LoopLock.Quant.guaranteed

~~~lean
@LoopLock.Quant.guaranteed : ∀ {cs : LoopLock.SAT.Raw} {q : Nat} {A : LoopLock.Board},
  LoopLock.SAT.Three cs →
    ∀ {x : Fin q → Bool},
      LoopLock.Quant.Shows cs x A →
        LoopLock.Quant.Wins (LoopLock.Quant.sideN cs q) (LoopLock.Quant.budgetK cs q + 2) A
          (LoopLock.Quant.send cs x (LoopLock.Quant.backupOrder cs x))
~~~

### LoopLock.Quant.hamiltonOrder_ok

~~~lean
@LoopLock.Quant.hamiltonOrder_ok : ∀ {q : Nat} (cs : LoopLock.SAT.Raw) (x : Fin q → Bool) (v : Int → Bool),
  (∀ (i : Fin q), v ↑↑i = x i) →
    LoopLock.Quant.Valid cs v →
      LoopLock.Order (LoopLock.Quant.net cs q).vs (LoopLock.Quant.hamiltonOrder cs x v) ∧
        LoopLock.path ((LoopLock.Quant.net cs q).edges x) (LoopLock.Quant.hamiltonOrder cs x v)
~~~

### LoopLock.Quant.hamiltonOrder_one

~~~lean
@LoopLock.Quant.hamiltonOrder_one : ∀ {q : Nat} (cs : LoopLock.SAT.Raw) (x : Fin q → Bool) (v : Int → Bool),
  (∀ (i : Fin q), v ↑↑i = x i) →
    LoopLock.Quant.Valid cs v →
      LoopLock.Order (LoopLock.Quant.net cs q).vs (LoopLock.Quant.hamiltonOrder cs x v) ∧
        LoopLock.pieces ((LoopLock.Quant.net cs q).edges x) (LoopLock.Quant.hamiltonOrder cs x v) = 1
~~~

### LoopLock.Quant.hamilton_iff

~~~lean
@LoopLock.Quant.hamilton_iff : ∀ {q : Nat} (cs : LoopLock.SAT.Raw) (x : Fin q → Bool),
  LoopLock.Hamiltonian (LoopLock.Quant.net cs q).vs ((LoopLock.Quant.net cs q).edges x) ↔ LoopLock.Quant.Accept cs x
~~~

### LoopLock.Quant.hits

~~~lean
@LoopLock.Quant.hits : ∀ {cs : LoopLock.SAT.Raw} {q : Nat} {A : LoopLock.Board},
  LoopLock.SAT.Three cs →
    ∀ {x : Fin q → Bool},
      LoopLock.Quant.Shows cs x A →
        LoopLock.Quant.Accept cs x → LoopLock.Tables.Exact (LoopLock.Quant.sideN cs q) A (LoopLock.Quant.budgetK cs q)
~~~

### LoopLock.Quant.isometry

~~~lean
@LoopLock.Quant.isometry : ∀ {cs : LoopLock.SAT.Raw} {q : Nat} {A B : LoopLock.Board},
  LoopLock.SAT.Three cs →
    ∀ {x y : Fin q → Bool},
      LoopLock.Quant.Shows cs x A →
        LoopLock.Quant.Shows cs y B →
          LoopLock.ThreeWay.differences (LoopLock.Quant.sideN cs q) A B =
            3 * LoopLock.ThreeWay.ham (LoopLock.Quant.ids q) x y
~~~

### LoopLock.Quant.metric

~~~lean
@LoopLock.Quant.metric : ∀ {cs : LoopLock.SAT.Raw} {q : Nat},
  LoopLock.SAT.Three cs →
    ∀ (x y : Fin q → Bool),
      LoopLock.ThreeWay.differences (LoopLock.Quant.net cs q).wideSide (LoopLock.Quant.table cs q x)
          (LoopLock.Quant.table cs q y) =
        3 * LoopLock.ThreeWay.ham (LoopLock.Quant.ids q) x y
~~~

### LoopLock.Quant.middle_side

~~~lean
LoopLock.Quant.middle_side : ∀ (q d : Nat) {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    (LoopLock.Quant.net (LoopLock.Quant.Middle.wrap cs q d) (LoopLock.Quant.Middle.dim q d)).wideSide +
        432 * ↑(LoopLock.Quant.lost cs) =
      7344 * ↑(List.length cs) + 1008 * ↑(LoopLock.SAT.names cs).length + 24870 * ↑(LoopLock.Quant.Middle.dim q d) +
        4465
~~~

### LoopLock.Quant.misses

~~~lean
@LoopLock.Quant.misses : ∀ {cs : LoopLock.SAT.Raw} {q : Nat} {A : LoopLock.Board},
  LoopLock.SAT.Three cs →
    ∀ {x : Fin q → Bool},
      LoopLock.Quant.Shows cs x A →
        ¬LoopLock.Quant.Accept cs x →
          LoopLock.Tables.Exact (LoopLock.Quant.sideN cs q) A (LoopLock.Quant.budgetK cs q + 2)
~~~

### LoopLock.Quant.optimal

~~~lean
@LoopLock.Quant.optimal : ∀ {cs : LoopLock.SAT.Raw} (q : Nat),
  LoopLock.SAT.Three cs →
    ∀ {n : Int} {U V : LoopLock.Board},
      0 < n →
        n % 2 = 1 →
          LoopLock.BoardPerm n U →
            LoopLock.BoardPerm n V →
              (∀ (T : LoopLock.Board), LoopLock.Choice.Both n U V T → LoopLock.Odd.Possible n T) →
                PuzzleLogic.Number (LoopLock.Odd.Completions n U V) (2 ^ q) →
                  LoopLock.ThreeWay.differences (LoopLock.Quant.sideN cs q)
                      (LoopLock.Quant.table cs q (LoopLock.Choice.off (Fin q)))
                      (LoopLock.Quant.table cs q (LoopLock.Choice.on (Fin q))) ≤
                    LoopLock.ThreeWay.differences n U V
~~~

### LoopLock.Quant.pair_code

~~~lean
@LoopLock.Quant.pair_code : ∀ {cs : LoopLock.SAT.Raw} (q : Nat),
  LoopLock.SAT.Three cs →
    LoopLock.Tables.Code (LoopLock.Quant.net cs q).side (LoopLock.Quant.net cs q).K (LoopLock.Quant.Accept cs)
      (LoopLock.Quant.net cs q).board
~~~

### LoopLock.Quant.possible

~~~lean
@LoopLock.Quant.possible : ∀ {cs : LoopLock.SAT.Raw} {q : Nat} {A : LoopLock.Board},
  LoopLock.SAT.Three cs → LoopLock.Quant.Completion cs q A → LoopLock.Odd.Possible (LoopLock.Quant.sideN cs q) A
~~~

### LoopLock.Quant.rejected

~~~lean
@LoopLock.Quant.rejected : ∀ {cs : LoopLock.SAT.Raw} (q : Nat),
  LoopLock.SAT.Three cs →
    ∀ (m : Nat),
      PuzzleLogic.Number
          (fun l =>
            LoopLock.Quant.printed cs q l ∧
              ¬LoopLock.Quant.pass (LoopLock.Quant.sideN cs q) (LoopLock.Quant.budgetK cs q) l)
          m ↔
        PuzzleLogic.Number (fun x => ¬LoopLock.Quant.Accept cs x) m
~~~

### LoopLock.Quant.same_print

~~~lean
@LoopLock.Quant.same_print : ∀ {cs : LoopLock.SAT.Raw} {q : Nat} {A B : LoopLock.Board},
  LoopLock.SAT.Three cs →
    ∀ {x : Fin q → Bool},
      LoopLock.Quant.Shows cs x A → LoopLock.Quant.Shows cs x B → LoopLock.Choice.Agrees (LoopLock.Quant.sideN cs q) A B
~~~

### LoopLock.Quant.sharp

~~~lean
LoopLock.Quant.sharp : ∀ (q : Nat) {cs : LoopLock.SAT.Raw},
  LoopLock.SAT.Three cs →
    45 * List.length cs + 18 * (LoopLock.SAT.names cs).length + 87 * q + 27 ≤ (LoopLock.Quant.net cs q).vs.length ∧
      (LoopLock.Quant.net cs q).vs.length ≤ 45 * List.length cs + 21 * (LoopLock.SAT.names cs).length + 87 * q + 27 ∧
        (LoopLock.Quant.net cs q).vs.length ≤ 108 * List.length cs + 87 * q + 27 ∧
          86 * (LoopLock.Quant.net cs q).ids.length + 27 ≤ (LoopLock.Quant.net cs q).base.length
~~~

### LoopLock.Quant.short_iff

~~~lean
@LoopLock.Quant.short_iff : ∀ {cs : LoopLock.SAT.Raw} {q : Nat} {A : LoopLock.Board},
  LoopLock.SAT.Three cs →
    ∀ {x : Fin q → Bool},
      LoopLock.Quant.Shows cs x A →
        (LoopLock.Tables.Within (LoopLock.Quant.sideN cs q) A (LoopLock.Quant.budgetK cs q) ↔
          LoopLock.Quant.Accept cs x)
~~~

### LoopLock.Quant.side_estimate

~~~lean
@LoopLock.Quant.side_estimate : ∀ {cs : LoopLock.SAT.Raw} (q : Nat),
  LoopLock.SAT.Three cs →
    2160 * ↑(List.length cs) + 4134 * ↑q + 1297 ≤ LoopLock.Quant.sideN cs q ∧
      LoopLock.Quant.sideN cs q ≤ 5184 * ↑(List.length cs) + 4134 * ↑q + 1297
~~~

### LoopLock.Quant.sound

~~~lean
LoopLock.Quant.sound : ∀ (q : Nat) {cs : LoopLock.SAT.Raw}, LoopLock.SAT.Three cs → (LoopLock.Quant.net cs q).Sound
~~~

### LoopLock.Quant.support

~~~lean
@LoopLock.Quant.support : ∀ {cs : LoopLock.SAT.Raw} (q : Nat),
  LoopLock.SAT.Three cs →
    LoopLock.ThreeWay.differences (LoopLock.Quant.net cs q).wideSide
        (LoopLock.Quant.table cs q (LoopLock.Choice.off (Fin q)))
        (LoopLock.Quant.table cs q (LoopLock.Choice.on (Fin q))) =
      3 * q
~~~

### LoopLock.Quant.triple_code

~~~lean
@LoopLock.Quant.triple_code : ∀ {cs : LoopLock.SAT.Raw} (q : Nat),
  LoopLock.SAT.Three cs →
    LoopLock.Tables.Code (LoopLock.Quant.net cs q).wideSide (LoopLock.Quant.net cs q).K (LoopLock.Quant.Accept cs)
      (LoopLock.Quant.net cs q).wideBoard
~~~

### LoopLock.Quant.universal

~~~lean
@LoopLock.Quant.universal : ∀ {cs : LoopLock.SAT.Raw} (q : Nat),
  LoopLock.SAT.Three cs →
    (LoopLock.Tables.Worst (LoopLock.Quant.net cs q).wideSide (LoopLock.Quant.table cs q (LoopLock.Choice.off (Fin q)))
        (LoopLock.Quant.table cs q (LoopLock.Choice.on (Fin q))) (LoopLock.Quant.net cs q).K ↔
      ∀ (x : Fin q → Bool), LoopLock.Quant.Accept cs x)
~~~

### LoopLock.Quant.witness_route

~~~lean
@LoopLock.Quant.witness_route : ∀ {cs : LoopLock.SAT.Raw} {q : Nat} {A : LoopLock.Board},
  LoopLock.SAT.Three cs →
    ∀ {x : Fin q → Bool},
      LoopLock.Quant.Shows cs x A →
        ∀ (v : Int → Bool),
          (∀ (i : Fin q), v ↑↑i = x i) →
            LoopLock.Quant.Valid cs v →
              LoopLock.Quant.Wins (LoopLock.Quant.sideN cs q) (LoopLock.Quant.budgetK cs q) A
                (LoopLock.Quant.send cs x (LoopLock.Quant.hamiltonOrder cs x v))
~~~

### LoopLock.Quant.worst_gap

~~~lean
@LoopLock.Quant.worst_gap : ∀ {cs : LoopLock.SAT.Raw} (q : Nat),
  LoopLock.SAT.Three cs →
    let value :=
      LoopLock.Tables.Value (LoopLock.Quant.sideN cs q) (LoopLock.Quant.table cs q (LoopLock.Choice.off (Fin q)))
        (LoopLock.Quant.table cs q (LoopLock.Choice.on (Fin q)));
    (∀ (x : Fin q → Bool), LoopLock.Quant.Accept cs x) ∧ value (LoopLock.Quant.budgetK cs q) ∨
      (∃ x, ¬LoopLock.Quant.Accept cs x) ∧ value (LoopLock.Quant.budgetK cs q + 2)
~~~

### LoopLock.Ternary.charge_trace

~~~lean
@LoopLock.Ternary.charge_trace : ∀ {n t : Int} {w : LoopLock.Word} {rows cols chosen bad : List Int}
  {x : Int → Int → Int},
  2 ≤ t →
    2 * t < n →
      ↑(List.length w) + 1 < n →
        cols.length ≤ rows.length →
          LoopLock.Signed n t rows cols x →
            LoopLock.distinct rows →
              LoopLock.validRows n w →
                LoopLock.Realizes n rows x w →
                  LoopLock.Ternary.Selection n t rows x w chosen [] bad →
                    LoopLock.distinct (LoopLock.scan chosen w) ∧
                      (∀ (r : Int), r ∈ LoopLock.scan chosen w ↔ r ∈ chosen) ∧
                        ↑rows.length + 2 * ↑bad.length + LoopLock.tour n x (LoopLock.scan chosen w) ≤ ↑(List.length w)
~~~

### LoopLock.Ternary.route_cost

~~~lean
@LoopLock.Ternary.route_cost : ∀ {n : Int} {rows : List Int} {own : Int → Int} {y : Int → Int → Int} {a : Int → Int},
  (∀ (i : Int), LoopLock.Ternary.ternary (y i)) →
    LoopLock.Ternary.ternary a →
      ∀ (pi : List Int),
        ↑(List.length (LoopLock.Ternary.route n rows own y a pi)) =
          ↑(LoopLock.unroll rows own pi).length + LoopLock.travel n y a pi
~~~

### LoopLock.Ternary.route_plan

~~~lean
@LoopLock.Ternary.route_plan : ∀ {n : Int} {rows pi : List Int} {own : Int → Int} {y : Int → Int → Int} {a : Int → Int},
  0 < n →
    (∀ (i : Int), LoopLock.Ternary.ternary (y i)) →
      (∀ (i : Int), LoopLock.periodic n (y i)) →
        LoopLock.Ternary.ternary a →
          LoopLock.periodic n a →
            LoopLock.distinct (LoopLock.unroll rows own pi) →
              LoopLock.Plan n (fun r => y (own r)) a (LoopLock.unroll rows own pi)
                (LoopLock.Ternary.route n rows own y a pi)
~~~

### LoopLock.ThreeWay.Spec.changes

~~~lean
@LoopLock.ThreeWay.Spec.changes : ∀ {I : Type} {n : Int} {rows cols : List Int} {ρ c : I → Int}
  {x : (I → Bool) → Int → Int → Int} {U V : LoopLock.Board} {u v : I → Bool} {p : LoopLock.Cell},
  LoopLock.ThreeWay.Spec n rows cols ρ c x →
    LoopLock.Choice.Table n (LoopLock.puzzle n rows (x u)) U →
      LoopLock.Choice.Table n (LoopLock.puzzle n rows (x v)) V →
        LoopLock.inside n p → (U p ≠ V p ↔ ∃ i s, u i ≠ v i ∧ p = LoopLock.ThreeWay.seat n ρ c x i s)
~~~

### LoopLock.ThreeWay.Spec.endpoint_count

~~~lean
@LoopLock.ThreeWay.Spec.endpoint_count : ∀ {I : Type} {n : Int} {rows cols : List Int} {ρ c : I → Int}
  {x : (I → Bool) → Int → Int → Int} {U V : LoopLock.Board},
  LoopLock.ThreeWay.Spec n rows cols ρ c x →
    ∀ {ids : List I},
      LoopLock.ThreeWay.Clean ids →
        (∀ (i : I), i ∈ ids) →
          LoopLock.Choice.Table n (LoopLock.puzzle n rows (x (LoopLock.Choice.off I))) U →
            LoopLock.Choice.Table n (LoopLock.puzzle n rows (x (LoopLock.Choice.on I))) V →
              LoopLock.ThreeWay.differences n U V = 3 * ids.length
~~~

### LoopLock.ThreeWay.Spec.hamming

~~~lean
@LoopLock.ThreeWay.Spec.hamming : ∀ {I : Type} {n : Int} {rows cols : List Int} {ρ c : I → Int}
  {x : (I → Bool) → Int → Int → Int} {U V : LoopLock.Board} {u v : I → Bool},
  LoopLock.ThreeWay.Spec n rows cols ρ c x →
    ∀ {ids : List I},
      LoopLock.ThreeWay.Clean ids →
        (∀ (i : I), i ∈ ids) →
          LoopLock.Choice.Table n (LoopLock.puzzle n rows (x u)) U →
            LoopLock.Choice.Table n (LoopLock.puzzle n rows (x v)) V →
              LoopLock.ThreeWay.differences n U V = 3 * LoopLock.ThreeWay.ham ids u v
~~~

### LoopLock.ThreeWay.Spec.recover

~~~lean
@LoopLock.ThreeWay.Spec.recover : ∀ {I : Type} {n : Int} {rows cols : List Int} {ρ c : I → Int}
  {x : (I → Bool) → Int → Int → Int} {U V A : LoopLock.Board},
  LoopLock.ThreeWay.Spec n rows cols ρ c x →
    LoopLock.Choice.Table n (LoopLock.puzzle n rows (x (LoopLock.Choice.off I))) U →
      LoopLock.Choice.Table n (LoopLock.puzzle n rows (x (LoopLock.Choice.on I))) V →
        (LoopLock.Choice.Both n U V A ↔
          LoopLock.Choice.Table n (LoopLock.puzzle n rows (x (LoopLock.Choice.tableRead n ρ c x A))) A)
~~~

### LoopLock.ThreeWay.Spec.relative

~~~lean
@LoopLock.ThreeWay.Spec.relative : ∀ {I : Type} {n : Int} {rows cols : List Int} {ρ c : I → Int}
  {x : (I → Bool) → Int → Int → Int} {V : LoopLock.Board},
  LoopLock.ThreeWay.Spec n rows cols ρ c x →
    LoopLock.Choice.Table n (LoopLock.puzzle n rows (x (LoopLock.Choice.on I))) V →
      ∀ (i : I) (s : LoopLock.ThreeWay.Slot),
        LoopLock.puzzle n rows (x (LoopLock.Choice.off I)) (V (LoopLock.ThreeWay.seat n ρ c x i s)) =
          LoopLock.ThreeWay.seat n ρ c x i (LoopLock.ThreeWay.spin s)
~~~

### LoopLock.ThreeWay.Spec.relative_fixed

~~~lean
@LoopLock.ThreeWay.Spec.relative_fixed : ∀ {I : Type} {n : Int} {rows cols : List Int} {ρ c : I → Int}
  {x : (I → Bool) → Int → Int → Int} {V : LoopLock.Board} {p : LoopLock.Cell},
  LoopLock.ThreeWay.Spec n rows cols ρ c x →
    LoopLock.Choice.Table n (LoopLock.puzzle n rows (x (LoopLock.Choice.on I))) V →
      LoopLock.inside n p →
        (∀ (i : I) (s : LoopLock.ThreeWay.Slot), p ≠ LoopLock.ThreeWay.seat n ρ c x i s) →
          LoopLock.puzzle n rows (x (LoopLock.Choice.off I)) (V p) = p
~~~

### LoopLock.ThreeWay.Spec.table_read

~~~lean
@LoopLock.ThreeWay.Spec.table_read : ∀ {I : Type} {n : Int} {rows cols : List Int} {ρ c : I → Int}
  {x : (I → Bool) → Int → Int → Int} {A : LoopLock.Board},
  LoopLock.ThreeWay.Spec n rows cols ρ c x →
    ∀ {w : I → Bool}, LoopLock.Choice.Table n (LoopLock.puzzle n rows (x w)) A → LoopLock.Choice.tableRead n ρ c x A = w
~~~

### LoopLock.ThreeWay.Spec.tables

~~~lean
@LoopLock.ThreeWay.Spec.tables : ∀ {I : Type} {n : Int} {rows cols : List Int} {ρ c : I → Int}
  {x : (I → Bool) → Int → Int → Int}, LoopLock.ThreeWay.Spec n rows cols ρ c x → LoopLock.Choice.ExactTables n rows x
~~~
