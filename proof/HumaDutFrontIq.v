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
From Huma Require Import HumaDutMatchFtq HumaDutMatchFtqView HumaDutMatchFtqLatch
  HumaDutMatchFtqLogic HumaDutMatchFtqMask HumaDutMatchFtqEdge HumaDutStqPack HumaDutLoadCore.
Import MatchFtq MatchFtqBus MatchFtqMask MatchFtqEdge.
From Huma Require Import HumaDutMatchDiagTrace HumaDutStq.
Import StqPack LoadLogic MatchFtq.
From Huma Require Import HumaDutCsrIrq HumaDutRobDoneGrant HumaDutMatchFront HumaDutMatchF2B HumaDutMatchF2BMask HumaDutMatchF2BRead HumaDutMatchF2BEdge HumaDutMatchHold HumaDutMatchSource.
From Huma Require Import HumaDutIqCount HumaDutIqCountEdge HumaDutMatchDecodeBus.
From Huma Require Import HumaDutFifoHistory HumaDutWalkNextIqStep HumaDutWalkNextIqOrigin HumaDutWalkNextIqRead.
From Huma Require Import HumaDutSlots HumaDutWalkNextBareLive HumaDutReadRoute HumaDutIqOccupied HumaDutFrontOrigin HumaDutMatchFtqRead HumaDutMatchFtqOrigin HumaDutWalkNextBareTrace HumaDutWalkNextIqRoute.
From Huma Require Import HumaDutFrontFlow HumaDutFrontCount.
Module FrontIq.
Import MatchFront.
Definition sends st := flag st 158769=true \/ flag st 158771=true.
Lemma taken d st : observed d st -> sends st -> IqCount.take st=true.
Proof.
 intros H T. destruct (FrontFlow.transfer _ _ H) as [A B].
 rewrite A in B. rewrite A. destruct (FrontFlow.split_send _ _ H) as [D F].
 change (flag st 158769=true \/ FrontCount.push st=true) in T.
 rewrite F,D in T. destruct (flag st 158759);[reflexivity|].
 rewrite andb_false_r in T. destruct T;discriminate.
Qed.
Lemma nonempty d st : observed d st -> sends st -> IqCount.size st<>0.
Proof.
 intros H T. pose proof (taken _ _ H T) as A.
 unfold IqCount.take in A. now rewrite andb_true_iff,negb_true_iff,Z.eqb_neq in A;destruct A.
Qed.
Lemma buffered s j q k : stored s j q=Sent k -> sends (cycle s k).
Proof.
 induction j;cbn [stored];[discriminate|].
 destruct (MatchF2BEdge.writes _ _) eqn:W;[|exact IHj].
 intro E. inversion E;subst. right. exact (proj1 ((proj1 (andb_true_iff _ _)) W)).
Qed.
Lemma forwarded s j k : transfer s j=Sent k -> sends (cycle s k).
Proof.
 unfold transfer. destruct (flag _ _) eqn:A;[intro E;inversion E;subst;now left|apply buffered].
Qed.
Lemma issued env s j k : allocation env s j=Sent k -> sends (cycle s k).
Proof.
 induction j;cbn [allocation];destruct (MatchHold.ready _);try apply forwarded;try discriminate.
 destruct (flag _ _);[exact IHj|discriminate].
Qed.
Theorem route init env s j i h : DutTrace.legal init env s j -> (0<h)%nat ->
 MatchFtqOrigin.last_write s j (MatchFtqRead.ftq (cycle s j) i) h ->
 exists t,(0<t)%nat /\ WalkIqRoute.route env s j i t.
Proof.
 intros L P W. destruct h as [|h];[lia|].
 pose proof (proj1 W) as B.
 destruct (FrontOrigin.allocated _ _ _ _ _ (WalkOrigin.prefix _ _ _ _ (S(S h)) L B)
   (proj1 (proj2 W))) as [k [K A]].
 destruct k as [|k];[lia|]. pose proof (MatchFront.before _ _ _ _ A) as J.
 pose proof (WalkOrigin.prefix _ _ _ _ (S k) L ltac:(lia)) as R.
 destruct (Frame.at_edge _ _ _ _ R) as [d H].
 destruct (IqOccupied.head _ _ _ _ R (nonempty _ _ H (issued _ _ _ _ A))) as [t [T Y]].
 exists t. split;[exact T|]. exists (S h),(S k). split;[exact W|]. split;[unfold MatchFront.source;rewrite A;reflexivity|exact Y].
Qed.
Lemma latest s j q : (exists h,(0<h<j)%nat /\ MatchFtqEdge.writes (cycle s h) q=true) ->
 exists h,(0<h)%nat /\ MatchFtqOrigin.last_write s j q h.
Proof.
 induction j as [|j IH];intros [h [B W]];[lia|].
 destruct (MatchFtqEdge.writes (cycle s j) q) eqn:X.
 - exists j. split;[lia|]. split;[lia|]. split;[exact X|intros;lia].
 - assert (h<>j) by (intro E;subst;congruence).
   assert (X0:(0<h<j)%nat) by lia. destruct (IH (ex_intro _ h (conj X0 W))) as [k [K [T [Y R]]]].
   exists k. split;[exact K|]. split;[lia|]. split;[exact Y|].
   intros m M. destruct (Nat.eq_dec m j) as [->|D];[exact X|apply R;lia].
Qed.
Definition history (env:nat->State) s j :=
 let i:=Slots.slot (env (S j)) in
 FrontOrigin.written s j i /\
 forall t,WalkIqRoute.route env s j i t -> (0<t)%nat ->
 WalkLive.last_bypass s t /\ WalkIqRoute.source_ok env s j t.
Theorem replay init env s j : DutTrace.legal init env s j ->
 history env s j -> WalkIqRoute.history env s j.
Proof.
 intros L [W R]. destruct (latest _ _ _ W) as [h [P A]].
 destruct (route _ _ _ _ _ _ L P A) as [t [T Q]].
 exists t. exact (conj Q (conj T (R t Q T))).
Qed.
End FrontIq.
