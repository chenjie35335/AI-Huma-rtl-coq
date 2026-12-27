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
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutCsrPathIqOrdered HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutExDivTrace HumaDutEdge.
From Huma Require Import HumaDutStateNextLocal.
From Huma Require Import HumaDutCsrPathIqOrdered HumaDutCsrPathIqRatAlign HumaDutStateNextLocal
 HumaDutStqFastTypeQBHeldOnceEdge HumaDutStqFastTypeQPlain HumaDutWbRobNonzero.
From Huma Require Import HumaDutStqDataVersion.

From Huma Require Import HumaDutRobDonePhysical HumaDutWbRobGeneration.
From Huma Require Import HumaDutRobDoneCursor HumaDutRobDonePort HumaDutMatchDecodeBus HumaDutEdge
 HumaDutRobDoneSpan HumaDutStqFastTypeQBPaidResident HumaDutPriority.

From Huma Require Import HumaDutStqFastTypeQBHeldQuietRat HumaDutStqFastTypeQBPayload
 HumaDutStqFastTypeQBPayloadAge HumaDutStqFastTypeQBDProducer HumaDutStqFastTypeQBDClosed
 HumaDutStqFastTypeQBDBound HumaDutStqFastTypeQBDHistory HumaDutFrontRetired HumaDutBus HumaDutLoadCore HumaDutGprPermit.
Module StqFastTypeQBHeldQuiet.
Import Bus LoadLogic WbRobRetained StqFastTypeQBPayload StqFastTypeQBPayloadAge StqDataVersion.
Lemma rst env q: DutTrace.signal (env q) reset_n_id 1 1 -> ExDivTrace.rst env q=true.
Proof. intros [_ V]. unfold ExDivTrace.rst,flag,word. rewrite V. reflexivity. Qed.
Lemma later init env s j i a b k p :
 DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 StqFastTypeQBDClosed.prior_safe env s j i -> span env s j i a b ->
 last (std s j i) a j k p -> (a<k)%nat.
Proof.
 intros L N Safe W X.
 pose proof (StqFastTypeQBDClosed.history _ _ _ _ L N (FrontRetired.pending _ _ _ _ L N) i Safe a b W) as G.
 destruct (StqFastTypeQBDBound.actual _ _ _ _ _ _ _ k p L N W G (proj1 X) (proj1 (proj2 X)))
   as (_&_&t&<-&z&_&_&T).
 exact (proj1 (StqFastTypeQBDHistory.earlier _ _ _ _ _ _ T)).
Qed.
Theorem reserved_lane init env s j i a b q n x :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) -> span env s j i a b ->
 (a<q<=j)%nat -> StateNextLocal.reserved (fst(s q)) n ->
 (forall d m,WbRobNonzero.allocated_lane s q n d m -> (a<S d \/ a=S d /\ b<=m)%nat) ->
 recorded_tag (fst(s q)) n<>snd (rs2 (fst(s j)) j i x).
Proof.
 intros L E I N B Q A D.
 pose proof (DutEdge.previous _ _ _ _ L) as Lj.
 destruct B as [[C [R [Act [Choice _]]]] _].
 assert (P:forall u,(q<=u<=j)%nat -> ExDivTrace.rst env u=true).
 { intros u T. apply rst. destruct (Nat.eq_dec u j) as [->|K];[exact (proj1 (proj2 E))|].
   exact (proj1 (proj1 (proj2 C) u ltac:(lia))). }
 assert (J:(0<a)%nat).
 { destruct a;[|lia]. pose proof (rst env O (proj1 (proj1 (proj2 C) O ltac:(lia)))) as V.
   change (MatchDecodeBus.powered (env O)=true) in V. rewrite (GprPermit.reset0 _ _ _ _ L) in V. discriminate. }
 destruct a as [|a];[lia|]. destruct j as [|j];[lia|].
 destruct (Frame.at_edge _ _ _ _ Lj) as [e H].
 assert (T:CsrPathIqOrdered.retired s (S j) i)
   by (split;[lia|exact (proj1 (proj2 (RobSpan.spec _ _ H) i) (proj2 (proj2 E)))]).
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S a) Lj ltac:(lia))) as [d V].
 pose proof (proj1 (RobPort.coordinates _ _ (RobCursor.on_trace _ _ _ _ Lj) I)) as Z.
 assert (O:WbRobGeneration.origin env s (S j) (RobPhysical.index (fst(s(S j))) i) a b)
   by exact (conj C (conj Act (StqFastTypeQBPaidResident.extract _ _ _ _ V Z R Choice))).
 unfold rs2. destruct (bitSlice x 20 25=?0) eqn:G;[exact (proj2 A)|].
 pose proof (bitSlice_bounds 20 25 x) as X. change (0<=bitSlice x 20 25<32) in X.
 apply Z.eqb_neq in G. rewrite <- (CsrPathIqRatAlign.version _ _ _ _ _ (bitSlice x 20 25) Lj I ltac:(lia)).
 exact (StqFastTypeQBHeldQuietRat.clean_lane init env s (S(S j)) (S j) i a b q n L N
    (FrontRetired.pending _ _ _ _ L N) ltac:(lia) P T O A
    ltac:(intros z m M;specialize (D z m M);lia) (S j) ltac:(lia) i (bitSlice x 20 25) ltac:(lia) ltac:(intros;lia) ltac:(lia)).
Qed.
Theorem reserved init env s j i a b q n x :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) -> span env s j i a b ->
 (a<q<=j)%nat -> StateNextLocal.reserved (fst(s q)) n ->
 (forall d m,WbRobNonzero.allocated_lane s q n d m -> (a<S d)%nat) ->
 recorded_tag (fst(s q)) n<>snd (rs2 (fst(s j)) j i x).
Proof.
 intros L E I N B Q A D. exact (reserved_lane init env s j i a b q n x L E I N B Q A (fun d m W=>or_introl (D d m W))).
Qed.
Theorem quiet init env s j i a b k x :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s (S j) -> span env s j i a b ->
 (a<k)%nat ->
 let v:=rs2 (fst(s j)) j i x in StqFastTypeQBHeldOnceEdge.quiet s k (fst v) (snd v).
Proof.
 intros L E I N B K v p Q n A R.
 pose proof (StqFastTypeQBDProducer.time (fst(s j)) j i x) as T. fold v in T.
 refine (reserved init env s j i a b (S p) n x L E I N B ltac:(lia) A _).
 intros d m [[W [_ X]] _]. destruct (Nat.eq_dec d (Nat.pred p)) as [Y|Y];[lia|].
 specialize (X p ltac:(lia)). congruence.
Qed.
End StqFastTypeQBHeldQuiet.
