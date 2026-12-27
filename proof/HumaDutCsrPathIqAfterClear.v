From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero HumaDutEdge.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutWbRobRetained HumaDutStateNextPoolHistory HumaDutStateNextWindow
 HumaDutCsrPathIqOnceGate HumaDutCsrPathIqOnceBirth HumaDutCsrPathIqMoveOnly HumaDutCsrPathIqMoveIdle
 HumaDutStateNextLocal HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited HumaDutStateNextArray
 HumaDutStateNextCounterPort HumaDutCsrPathIqAfterLast HumaDutCsrPathIqOncePool HumaDutCsrPathIqPtrFinish
 HumaDutCsrPathRefEdge HumaDutCsrPathRefGap HumaDutExDivTrace HumaDutEdge HumaDutFrontRetired HumaDutBus.
Import Bus.
Module CsrPathIqAfterClear.
Import WbRobRetained StateNextPoolHistory StateNextWindow CsrPathIqOnceGate CsrPathIqOnceBirth.
Theorem clear init env s j n:
 DutTrace.legal init env s (S j) -> DutTrace.signal (env j) reset_n_id 1 1 ->
 DutTrace.signal (env (S j)) reset_n_id 1 1 ->
 StqFastTypeQPlain.no_atomic s (S j) -> (0<j)%nat ->
 StateNextLocal.reserved (fst(s j)) n -> StateNextCounterPort.count (fst(s(S j))) (recorded_tag (fst(s j)) n)=0.
Proof.
 intros L R0 R1 N J Res.
 assert (R:ExDivTrace.rst env j=true).
 { unfold ExDivTrace.rst,flag,word. rewrite (proj2 R0). reflexivity. }
 pose proof (FrontRetired.pending _ _ _ _ L N) as P.
 pose proof (CsrPathIqAfterLast.fresh _ _ _ _ _ L R0 R1 ltac:(intros x i X;apply N;lia)
   ltac:(intros x X;apply P;lia) Res) as Y.
 pose proof (CsrPathIqOncePool.separated _ _ _ _ L N P (CsrPathIqPtrFinish.once _ _ _ _ L N P)) as Sep.
 pose proof (DutEdge.previous _ _ _ _ L) as U.
 pose proof (CsrPathIqMoveOnly.prior _ _ _ _ L N P j ltac:(lia) ltac:(intros x B;apply Sep;lia)) as F.
 destruct (CsrPathIqMoveIdle.original _ _ _ _ _ U J Res) as (t&m&p&h&D&S0&E&G).
 set (v:=recorded_tag (fst(s j)) n) in *. set (a:=address (fst(s p)) h) in *.
 destruct Res as [[B0 _] NZ].
 pose proof (proj1 (proj1 D)) as T. pose proof (proj1 S0) as PS.
 assert (B:0<=a<128) by (apply Z.mod_pos_bound;lia).
 assert (X:v=StateNextArray.data (fst(s p)) a) by exact (proj2 (proj2 (proj2 (proj2 G)))).
 pose proof (prefix _ _ _ _ p U ltac:(lia)) as Lp.
 destruct (StateNextPoolHistory.latest _ _ _ _ _ _ Lp (proj1 PS) B (eq_sym X)) as (q&W).
 assert (V:0<v<128).
 { destruct (Frame.at_edge _ _ _ _ Lp) as [d H].
   assert (L0:0<=v<128) by (rewrite X;exact (proj1 (good_tap _ _ H 7 _ ltac:(lia) (proj2 (StateNextArray.fields _ B))))).
   change (v<>0) in NZ. lia. }
 assert (Prev:proved env s j 8).
 { intros u l Pos M C R2 E0. unfold before in C. exact (Sep u ltac:(lia) R2 l M E0). }
 pose proof (proj1 W) as Q.
 destruct (start _ _ _ _ _ _ _ (prefix _ _ _ _ q U ltac:(lia)) B W) as [z K].
 pose proof (CsrPathIqMoveOnly.interval _ _ _ _ _ _ _ _ _ _ _ U R B0 NZ D (proj2 PS) (proj1 (proj2 S0))
    ltac:(intros x M;exact (proj1 (proj2 (proj2 (proj2 (proj2 S0))) _ M))) W) as A.
 pose proof (intact init env s (S j) j L N P ltac:(lia) F 8 q z a v ltac:(lia) ltac:(lia) V B K A Prev
   (Y _ _ _ _ _ D S0 E G W)) as Guard.
 pose proof (CsrPathRefGap.zero _ _ _ q j 8 v p a U ltac:(lia) B ltac:(lia) NZ W ltac:(intros;apply A;lia) Guard) as Zero.
 pose proof (CsrPathRefEdge.tick _ _ _ _ (Z.to_nat v) L ltac:(lia)) as Tick.
 rewrite R,Z2Nat.id,Zero in Tick by lia. exact Tick.
Qed.
End CsrPathIqAfterClear.
