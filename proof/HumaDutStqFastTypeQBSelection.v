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

From Huma Require Import HumaDutReadZero HumaDutPc HumaDutFetchLine.
Import Bus Pack Select ReadZero.
From Huma Require Import HumaDutDest HumaDutFtqPcIndex HumaDutReadBank HumaDutCapture HumaDutCapture0 HumaDutEdge HumaDutEdgeRetire.
Import FtqPcIndex.
From Huma Require Import HumaDutMatchTree HumaDutMatchExtract HumaDutMatchPipe HumaDutMatchRename HumaDutMatchDecode
  HumaDutMatchFtqLogic HumaDutLoadCore HumaDutMatchLatch HumaDutMatchDispatch HumaDutStqWrite.
Import MatchTree MatchExtract MatchPipe LoadLogic.
From Huma Require Import HumaDutMatchDecodeBus HumaDutMatchReplay.
Import MatchDecodeBus MatchReplay.
From Huma Require Import HumaDutMatchPipeEdge HumaDutStq HumaDutExLoadBits HumaDutStqFastTypeQBMatrix HumaDutStqFastTypeQBClear HumaDutStqFastTypeQBDispatch.
From Huma Require Import HumaDutStqFastTypeQBStage .
From Huma Require Import HumaDutStqFastTypeQBTransfer .
From Huma Require Import HumaDutStqFastTypeQBStageBits .
From Huma Require Import HumaDutStqFastTypeQBEdge HumaDutStqFastTypeQBTrace.
From Huma Require Import HumaDutStqFastTypeQBTime .
From Huma Require Import HumaDutStqFastTypeQBPrefix HumaDutReadRoute.
From Huma Require Import HumaDutStqFastTypeQBPack .
From Huma Require Import HumaDutStqFastTypeQBNow .
From Huma Require Import HumaDutStqFastTypeQBNowEdge .
From Huma Require Import HumaDutStqFastTypeQBFree HumaDutStqFastTypeQBGrantTree HumaDutStqFastTypeQBGrantPins.
From Huma Require Import HumaDutStqFastTypeQBSlots HumaDutWbRobMask HumaDutRobDoneTally HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutStqFastTypeQBRankPins HumaDutNpcNextCond.
From Huma Require Import HumaDutStqFastTypeQBRank HumaDutStqFastTypeQBFire.
Module StqFastTypeQBSelection.
Import ExLoadBits StqFastTypeQBPack StqFastTypeQBPrefix StqFastTypeQBGrantTree
 StqFastTypeQBGrantPins StqFastTypeQBRankPins StqFastTypeQBRank.
Section Logic.
Context {d st} (H:observed d st).
Lemma root_width br t : check (WbRobMask.cache StqFastTypeQBGrantPins.pages) br t=true ->
 atwidth (root t) 32.
Proof.
 destruct t;cbn [check root];rewrite andb_true_iff;intros [_ D];exact (ReadZero.width_of _ _ _ (sound _ _ _ _ D)).
Qed.
Lemma hit br t k :
 atwidth br 1 -> check (WbRobMask.cache StqFastTypeQBGrantPins.pages) br t=true -> 0<=k<32 ->
 Z.testbit (word st (id (root t))) k=true ->
 flag st (id br)=true /\ exists a b,In (a,b) (inputs_of t) /\
 Z.testbit (word st (id a)) k=true /\ flag st (id b)=true.
Proof.
 intro W. induction t as [out data select rank|out l L r R];cbn [check root inputs_of];
 rewrite !andb_true_iff;intros C K T.
 - destruct C as [[[A B] D] E].
   pose proof (LoadLogic.gate_and d st H _ _ _ _ _ _ _ (sound _ _ _ _ D)
    (tap_bit _ _ H _ _ _ W) (tap_bit _ _ H _ _ _ (width_sound _ _ _ A))) as G.
   pose proof (drive d st H _ 32 _ _ ltac:(lia) (sound _ _ _ _ E)
    (conjunction d st 32 _ _ _ _
      (from_good d st 32 (op data) _ (PhysicalPc.get d st H _ _ _ _ (width_sound _ _ _ B)))
      (StqFastTypeQBFire.fill32 (d:=d) (st:=st) (op select) _ G)) k K) as X.
   unfold ExLoadBits.test in X. rewrite X,!andb_true_iff in T. destruct T as [Y [P Q]].
   split;[assumption|exists data,rank;split;[left;reflexivity|split;assumption]].
 - destruct C as [[A B] D].
   pose proof (drive d st H _ 32 _ _ ltac:(lia) (sound _ _ _ _ D)
    (disjunction d st 32 _ _ _ _
      (from_good d st 32 (op (root l)) _ (PhysicalPc.get d st H _ _ _ _ (root_width _ _ A)))
      (from_good d st 32 (op (root r)) _ (PhysicalPc.get d st H _ _ _ _ (root_width _ _ B)))) k K) as X.
   unfold ExLoadBits.test in X. rewrite X,orb_true_iff in T.
   destruct T as [Y|Y].
   + destruct (L A K Y) as [P [a [b [M V]]]]. split;[assumption|exists a,b]. rewrite in_app_iff. tauto.
   + destruct (R B K Y) as [P [a [b [M V]]]]. split;[assumption|exists a,b]. rewrite in_app_iff. tauto.
Qed.
Lemma assigned i k : (i<8)%nat -> 0<=k<32 -> tag st i k=true ->
 branch st i=true /\ exists j,(j<8)%nat /\ rank st i=Z.of_nat j /\ StqFastTypeQBSlots.selected st j k=true.
Proof.
 intros I K T. destruct (verified_lane i I) as [E [B C]].
 unfold tag in T. rewrite <-E in T.
 destruct (hit _ _ _ B C K T) as [P [a [b [M [Y V]]]]]. split;[exact P|].
 rewrite (layout _ I) in M. apply in_map_iff in M. destruct M as [j [J X]].
 apply in_seq in X. inversion J;subst. exists j. split;[lia|].
 exact (conj (comparison H i j I ltac:(lia) V) Y).
Qed.
Lemma unique i b k : (i<8)%nat -> (b<8)%nat -> 0<=k<32 ->
 tag st i k=true -> tag st b k=true -> i=b.
Proof.
 intros I B K T U. destruct (assigned _ _ I K T) as [A [u [V [X P]]]].
 destruct (assigned _ _ B K U) as [D [v [W [Y Q]]]].
 pose proof (StqFastTypeQBSlots.unique H _ _ _ V W K P Q) as R.
 unfold rank in *. destruct (Nat.lt_trichotomy i b) as [E|[E|E]];[|assumption|].
 - pose proof (RobEnqueue.ordered _ _ _ E A). lia.
 - pose proof (RobEnqueue.ordered _ _ _ E D). lia.
Qed.
Lemma free_tag i k : (i<8)%nat -> 0<=k<32 -> tag st i k=true -> StqFastTypeQBFree.free st k=true.
Proof.
 intros I K T. destruct (assigned _ _ I K T) as [_ [u [V [_ P]]]].
 exact (StqFastTypeQBSlots.from_free H _ _ V K P).
Qed.
End Logic.
End StqFastTypeQBSelection.
