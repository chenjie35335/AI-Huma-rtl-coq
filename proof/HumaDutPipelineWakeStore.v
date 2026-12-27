From Huma Require Import HumaDutStqFastTypeQBWakeLaunch.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From Huma Require Import HumaDutStqFastTypeQBPayload.
From Huma Require Import HumaDutStqFastTypeQBPayloadAge HumaDutStqDataVersion.

From Huma Require Import HumaDutStqDataVersion.
From Huma Require Import HumaDutStqFastTypeQBDProducer HumaDutStqFastTypeQBDSample.

From Huma Require Import HumaDutStqFastTypeQBHeldTime HumaDutMatchReplay HumaDutStqDataTag
 HumaDutPriority.

From Huma Require Import HumaDutFrontRetired.

From Huma Require Import HumaDutPipelineJoint HumaDutPipelinePending.
From Huma Require Import HumaDutEdge HumaDutPipelineSource HumaDutStqFastTypeQBHeldQuiet
 HumaDutStqFastTypeQBHeldOnceEdge.
From Huma Require Import HumaDutGprPermit HumaDutMatchDecodeBus.
From Huma Require Import HumaDutStqFastTypeQBHeldSeedOnce.
From Huma Require Import HumaDutStqFastTypeQBWakeCover HumaDutStqFastTypeQBWakeName HumaDutMatchReplay.
From Huma Require Import HumaDutStqFastTypeQBWakeStart.
From Huma Require Import HumaDutStqFastTypeQBWakeSeed.
From Huma Require Import HumaDutStqFastTypeQPlain.
From Huma Require Import HumaDutNpcDeepLdIqBusyWindow.
From Huma Require Import HumaDutPipelineCarrySource HumaDutStqFastTypeQBPaidResident
 HumaDutStqFastTypeQBDTag HumaDutStqFastTypeQBWakeDemand HumaDutPc HumaDutFrame
 HumaDutPipelineHeldAge HumaDutNpcDeepLdIqAgLock HumaDutNpcDeepLdIqAgPressure HumaDutStqDataForward
 HumaDutStqFastTypeQBHeldWideTime.
From Huma Require Import HumaDutWbRobNonzero HumaDutRobDonePhysical.
From Huma Require Import HumaDutPipelineCarryWake HumaDutNpcDeepLdIqAgAnswer HumaDutPipelineHeldPort.

From Huma Require Import HumaDutPipelineWakeFind HumaDutPipelineWakeEarly HumaDutPipelineSeed
 HumaDutStqFastTypeQBHeldReplay HumaDutStqFastTypeQBHeldValue HumaDutStqFastTypeQBFProducer
 HumaDutStqDataProducer HumaDutStqDataSelect HumaDutStqDataPrf HumaDutStateNextLocal
 HumaDutNpcDeepLdIqLsuConsistent HumaDutStqFastTypeQBHeldWaiting.
Module PipelineWakeStore.
Import StqFastTypeQBPayload StqFastTypeQBPayloadAge StqDataVersion StqFastTypeQBDProducer
 StqFastTypeQBHeldTime PipelineWakeFind.
Definition inputs env s j i x :=
 let v:=rs2 (fst(s j)) j i x in
 snd v<>0 -> StqFastTypeQPlain.no_atomic s (S j) /\
 forall t b,span env s j i (S t) b ->
 forall k l,last (std s j i) (S t) j k l ->
 forall p n u,(p<k /\ u<18)%nat -> pulse s t (snd v) p n u ->
 NpcDeepLdIqLsuConsistent.permitted (fst(s(stamp p u))) n.
Lemma absent s t v k q :
 ~triggered s t v k -> (S t<=q<k)%nat -> NpcDeepLdIqAgAnswer.stripped s q v k.
Proof.
 intros D Q p n u P I F E G W M Y _ U _.
 exfalso. apply D. exists p. split;[lia|]. exists n. split;[exact (proj1 (proj1 (proj1 (proj1 G))))|].
 exists u. split;[exact I|].
 refine (conj (proj1 P) (conj U (conj F (conj E (conj G _))))). intros y T;apply Y;lia.
Qed.
Theorem issued init env s j i x :
 DutTrace.legal init env s (S j) -> Priority.event (env j) (env(S j)) (fst(s j)) i ->
 (i<8)%nat -> StqFastTypeQPlain.no_atomic s j ->
 MatchReplay.dispatched s j i=x -> inputs env s j i x ->
 StqFastTypeQBHeldReplay.pointwise env s j i x.
Proof.
 intros L E I Nj DX Y a b k l w B V W.
 pose proof (DutEdge.previous _ _ _ _ L) as Lj.
 pose proof (FrontRetired.pending _ _ _ _ Lj Nj) as Pend.
 pose proof (StqFastTypeQBWakeName.name _ _ _ _ _ _ _ _ Lj E I Nj B DX) as X.
 destruct (StqFastTypeQBFProducer.dispatched _ _ _ _ _ _ _ _ _ Lj Nj Pend B V) as [D O].
 rewrite X in D,O.
 set (v:=rs2 (fst(s j)) j i x) in *.
 destruct (Z.eq_dec (snd v) 0) as [Z|NZ].
 { unfold StqDataProducer.result,fetch. cbv zeta. rewrite O,Z,Z.eqb_refl. reflexivity. }
 destruct (Y NZ) as [N A].
 destruct (StqFastTypeQBWakeLaunch.dispatched init env s j i a b k l Lj Nj Pend B V) as [T _].
 pose proof (proj1 V) as Time.
 destruct (StqFastTypeQBDSample.replay _ _ _ _ _ _ _ Lj B) as (r&h&_&H&_).
 pose proof (proj1 H) as H0.
 destruct a as [|t];[lia|].
 pose proof (time (fst(s j)) j i x) as J. fold v in J.
 destruct (active _ _ _ _ _ _ _ k x Lj E B Time) as [K F]. fold v in K,F.
 pose proof (StqDataTag.prefix _ _ _ _ _ Lj (proj2 J)) as Lt.
 assert (Ready:ready env s (S t) (fst v)).
 { intros y Q. destruct (proj1 (proj2 (proj1 (proj1 B))) y ltac:(lia)) as [R [G _]]. exact (conj R G). }
 destruct (probe s t (snd v) k) as [(p&P&n&Bound&u&U&Pulse)|Empty].
 2:{ refine (StqFastTypeQBHeldValue.result_all _ _ _ _ _ _ v Lt W K F ltac:(intros y Q;apply Ready;lia) D O _).
     intro R. apply (PipelineSeed.certified init env s j i x (S t) b k l L E I DX N B V R).
     right. intros q Q. exact (absent s t (snd v) k q Empty Q). }
 assert (Power:DutTrace.signal (env (S p)) reset_n_id 1 1).
 { destruct (lt_dec p t) as [Q|Q];[|exact (proj1 (Ready (S p) ltac:(lia)))].
   destruct Pulse as (_&_&_&_&_&G).
   exact (StateNextLocal.nonzero_running _ _ _ _ _ (StqDataTag.prefix _ _ _ _ (S(S p)) L ltac:(lia))
     (proj1 (proj1 (G (S(S p)) ltac:(lia))))). }
 destruct (selected init env s (S j) t (snd v) p n u L N ltac:(lia) Power U Pulse) as [Stamp [Hist [z M]]].
 pose proof (A t b B k l V p n u ltac:(lia) Pulse) as Perm.
 pose proof (StqFastTypeQBPaidResident.location _ _ _ _ _ _ _ Lj (proj1 B)) as R0.
 assert (Origin:WbRobNonzero.allocated_lane s j (RobPhysical.index (fst(s j)) i) t b).
 { exact (conj (conj (proj1 (proj1 R0)) (conj (proj1 (proj2 (proj1 B))) (proj2 (proj2 (proj1 R0))))) (proj2 R0)). }
 pose proof (proj1 (PipelineSeed.locked init env s j i (S t) b k x L E I N B ltac:(lia) X NZ)) as Range.
 pose proof (proj2 (PipelinePending.combined _ _ _ _ Lt
    (PipelineJoint.plain _ _ _ N (Nat.le_trans _ j _ (proj2 J) (Nat.le_succ_diag_r j))))) as C.
 pose proof (StqFastTypeQBHeldQuiet.quiet init env s j i (S t) b (S(S t)) x L E I N B ltac:(lia)) as Q.
 unfold StqDataProducer.result. cbv zeta. rewrite D,O,(proj2 (Z.eqb_neq (snd v) 0) NZ). f_equal.
 unfold v,rs2 in *. cbv zeta in *. destruct (bitSlice x 20 25=?0) eqn:Z;[contradiction NZ;reflexivity|].
 apply Z.eqb_neq in Z. pose proof (bitSlice_bounds 20 25 x) as R. change (0<=bitSlice x 20 25<32) in R.
 exact (PipelineWakeEarly.read init env s j i t b (stamp p u) n (bitSlice x 20 25) z k L E I N Origin
    ltac:(lia) ltac:(lia) Range K (or_intror M) Hist (fun _=>Perm) C Ready Q).
Qed.
End PipelineWakeStore.
