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
From Huma Require Import HumaDutMatchReplay HumaDutFrontWindow HumaDutFrontSweep HumaDutFrontIq HumaDutPtabFlow.
Module FrontPacket.
Import MatchFront.
Definition initialized env s j q :=
 FrontWindow.recent s j q \/ FrontSweep.known s j q \/ FrontSweep.full env s j.
Lemma known init env s j q : DutTrace.legal init env s j -> 0<=q<64 ->
 initialized env s j q -> FrontSweep.known s j q.
Proof.
 intros L Q [R|[R|R]];[exact (FrontWindow.included _ _ _ _ _ L Q R)|exact R|].
 exact (FrontWindow.included _ _ _ _ _ L Q (FrontWindow.swept _ _ _ _ _ L R)).
Qed.
Lemma last env s j q h : MatchFtqOrigin.last_write s j q h ->
 MatchSource.trace env s j q=allocation env s h.
Proof.
 induction j as [|j IH];intros (T&W&X);[lia|].
 cbn [MatchSource.trace]. destruct (Nat.eq_dec h j) as [->|B].
 - unfold cycle,MatchReplay.at_cycle in *. now rewrite W.
 - unfold cycle,MatchReplay.at_cycle in *. rewrite (X j ltac:(lia)).
   apply IH. split;[lia|]. split;[exact W|intros;apply X;lia].
Qed.
Definition path env s j q h k t p :=
 (0<t<k)%nat /\ (k<=h<j)%nat /\ (0<p)%nat /\ MatchFtqOrigin.last_write s j q h /\
 allocation env s h=Sent k /\ MatchSource.trace env s j q=Sent k /\
 WalkIqOrigin.source s k=Some t /\ PtabFlow.source s k=Some p.
Theorem origin init env s j q : DutTrace.legal init env s j ->
 FrontSweep.known s j q -> exists h k t p,path env s j q h k t p.
Proof.
 intros L R. destruct (FrontIq.latest _ _ _ R) as [[|h] [B W]];[lia|].
 pose proof (proj1 W) as Y.
 destruct (FrontOrigin.allocated _ _ _ _ _ (WalkOrigin.prefix _ _ _ _ (S(S h)) L Y)
   (proj1 (proj2 W))) as [[|k] [K A]];[lia|].
 pose proof (MatchFront.before _ _ _ _ A) as J.
 pose proof (WalkOrigin.prefix _ _ _ _ (S k) L ltac:(lia)) as G.
 destruct (Frame.at_edge _ _ _ _ G) as [d H].
 pose proof (FrontIq.issued _ _ _ _ A) as V.
 destruct (IqOccupied.head _ _ _ _ G (FrontIq.nonempty _ _ H V)) as [t [T U]].
 pose proof (proj1 (WalkIqOrigin.decode _ _ _ _ _ G U)) as D.
 destruct (PtabFlow.head _ _ _ _ G (FrontIq.taken _ _ H V)) as [p [P X]].
 exists (S h),(S k),t,p. split;[lia|]. split;[lia|].
 exact (conj P (conj W (conj A (conj (eq_trans (last _ _ _ _ _ W) A) (conj U X))))).
Qed.
End FrontPacket.
