From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLine HumaDutWbRobMask
  HumaDutLoadAddress.
From Huma Require Import HumaDutWbRobStep HumaDutWbRobPending HumaDutWbRobRest HumaDutWbRobCapture HumaDutWbRobEdge HumaDutReclaim HumaDutCapture HumaDutRobDoneIndex HumaDutMatchFtqLogic.
From Huma Require Import HumaDutStqFastTypeQBFBits HumaDutWbRobReflect HumaDutResultCheck HumaDutStqFastTypeQPulse HumaDutStq HumaDutStqUpdate.
From Huma Require Import HumaDutStqFastTypeQBFCert HumaDutStqFastTypeQPeek HumaDutStqFastTypeQValid HumaDutStqFastTypeQBPayloadFault HumaDutStqArray HumaDutMemReadyQueue HumaDutStqFastTypeQBPayloadValid.
From Huma Require Import HumaDutStqFastTypeQBFRead .
From Huma Require Import HumaDutStqFastTypeQBFChain HumaDutWbRobKeep HumaDutMatchExtract HumaDutWbRobCommit HumaDutMatchPath.
From Huma Require Import HumaDutStqFastTypeQBFRegister HumaDutSqNextFields HumaDutSqNextEntries HumaDutRobDonePhysical HumaDutRobDoneUnpack HumaDutRobDoneHistory HumaDutStqFastTypeRetire HumaDutRobFlags HumaDutPriority HumaDutLdEnable HumaDutWbRobRetained HumaDutStqFastTypeQBFRead.
Module StqFastTypeQBFClear.
Import WbRob WbRobMask WbRobStep Select.
Local Notation net := (row_at cells).

Import StqFastTypeQBFRegister.

Lemma store_leaf d st n : observed d st -> (n<128)%nat ->
  bitSlice (SqNextEntries.entry st (n mod 8) (n/8)) 13 14 = word st (RobIndex.phy_idx n+3).
Proof.
  intros H N. assert (B:(n mod 8 < 8)%nat) by (apply Nat.mod_upper_bound;lia).
  assert (L:(n/8 < 16)%nat) by (apply Nat.div_lt_upper_bound;lia).
  pose proof (SqNextFields.read d st H (n mod 8) (n/8) 13 (SqNextEntries.start (n mod 8) (n/8) + 22) 1 B L eq_refl) as Q.
  unfold RobIndex.phy_idx.
  replace (256620 + 464 * Z.of_nat (n mod 8) + 29 * RobIndex.rank (n/8)+3)
    with (SqNextEntries.start (n mod 8) (n/8)+22).
  - exact Q.
  - unfold SqNextEntries.start. change (256601 + 464 * Z.of_nat (n mod 8) +
      29 * RobIndex.rank (n/8) + 22 = 256620 + 464 * Z.of_nat (n mod 8) + 29 * RobIndex.rank (n/8)+3). lia.
Qed.

Theorem clear start env s j i :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst(s j)) i ->
 LdEnable.trap (fst(s j))=false -> fault (fst(s j)) (RobPhysical.index (fst(s j)) i)=false.
Proof.
 intros L E T.
 destruct (RobPhysical.event _ _ _ _ _ L E) as (I&_&_&Q). destruct (Q _ (le_n _)) as (N&R&_).
 pose proof (StqFastTypeRetire.clean _ _ _ _ _ L I E T) as A.
 unfold RobFlags.exceptions in A. rewrite !orb_false_iff in A.
 pose proof (proj2 (proj1 (proj1 A))) as X.
 unfold RobFlags.on,RobFlags.row,pick in X. cbn [offset key] in X.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [d H].
 rewrite R in X. unfold RobPhysical.entry in X.
 change ((bitSlice (SqNextEntries.entry (fst(s j)) (RobPhysical.index (fst(s j)) i mod 8) (RobPhysical.index (fst(s j)) i/8)) 13 14=?1)=false) in X.
 now rewrite (store_leaf _ _ _ H N) in X.
Qed.
Lemma retained start env s j a n m :
 DutTrace.legal start env s j -> (n<128)%nat -> RobHistory.continuous env s a j n ->
 (a<m<=j)%nat -> fault (fst(s m)) n=true -> fault (fst(s j)) n=true.
Proof.
 intros L N [_ [Run Free]] [B M] A. revert L Run Free. induction M as [|j M IH];intros L Run Free;[exact A|].
 refine (step _ _ _ _ _ L N (proj1 (Run j ltac:(lia))) (Free j ltac:(lia)) (or_introl _)).
 apply (IH (DutEdge.previous _ _ _ _ L));intros k K;[apply Run|apply Free];lia.
Qed.
Lemma response start env s j i a k r :
 DutTrace.legal start env s (S j) -> Priority.event (env j) (env (S j)) (fst(s j)) i ->
 LdEnable.trap (fst(s j))=false ->
 let n:=RobPhysical.index (fst(s j)) i in
 RobHistory.continuous env s a j n -> (a<k<j)%nat -> (r<3)%nat ->
 flag (fst(s k)) (Stq.id (fst (StqFastTypeQPulse.gate r n)))=true ->
 StqFastTypeQBFRead.received (fst(s k)) r=false.
Proof.
 intros L E T n C K R P. destruct (StqFastTypeQBFRead.received _ _) eqn:F;[|reflexivity].
 destruct (RobPhysical.event _ _ _ _ _ L E) as (_&_&_&Q). pose proof (proj1 (Q _ (le_n _))) as N.
 pose proof (DutEdge.previous _ _ _ _ L) as J. pose proof (MatchPath.earlier _ _ _ _ (S k) J ltac:(lia)) as U.
 assert (A:memory (fst(s k)) n) by (exists r;auto).
 pose proof (step _ _ _ _ n U N (proj1 (proj1 (proj2 C) k ltac:(lia))) (proj2 (proj2 C) k ltac:(lia)) (or_intror A)) as D.
 pose proof (retained _ _ _ _ _ _ (S k) J N C ltac:(lia) D) as B.
 fold n in B. pose proof (clear _ _ _ _ _ L E T) as X. fold n in X. congruence.
Qed.
End StqFastTypeQBFClear.
