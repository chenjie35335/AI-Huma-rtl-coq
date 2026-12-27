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
From Huma Require Import HumaDutFrontCount HumaDutFrontCountEdge HumaDutFrontOccupied HumaDutMatchDecodeBus HumaDutResetPropagate HumaDutResetEval HumaDutResetZero HumaDutExDivTrace HumaDutExDivZero.
From Huma Require Import HumaDutFrontValid HumaDutMatchFtqRead.
Module FrontOrigin.
Import MatchFront.
Lemma no_prior init env s j :
 DutTrace.legal init env s (S (S j)) ->
 (forall k,(0<k)%nat -> allocation env s (S j)<>Sent k) ->
 word (cycle s (S j)) 108082=0 /\ word (cycle s (S (S j))) 260569=0.
Proof.
 induction j as [|j IH];intro L;apply (FrontValid.propagate _ _ _ _ L).
 - destruct L as (m & ins & outs & rows & _ & _ & _ & _ & _ & [_ Z] & _).
   unfold flag,word. change (sfind 2 (env O)=value 1 0) in Z. rewrite Z. discriminate.
 - intros _ A. exact (proj2 (IH (DutEdge.previous _ _ _ _ L) A)).
Qed.
Lemma allocated init env s j q :
 DutTrace.legal init env s (S (S j)) ->
 MatchFtqEdge.writes (cycle s (S j)) q=true -> exists k,(0<k)%nat /\ allocation env s (S j)=Sent k.
Proof.
 intros L W. destruct (allocation env s (S j)) as [x|[|k]] eqn:A;[| |exists (S k);split;[lia|reflexivity]];
 assert (P:forall k,(0<k)%nat -> allocation env s (S j)<>Sent k) by (intros [|k] K;[lia|rewrite A;discriminate]);
 pose proof (proj1 (no_prior _ _ _ _ L P)) as Z;
 unfold MatchFtqEdge.writes,MatchFtqBus.enabled,flag in W; rewrite Z in W; discriminate.
Qed.
Definition written s j i :=
 let q:=MatchFtqRead.ftq (cycle s j) i in
 exists h,(0<h<j)%nat /\ MatchFtqEdge.writes (cycle s h) q=true.
Lemma recent init env s j q h :
 DutTrace.legal init env s j -> (0<h<j)%nat ->
 MatchFtqEdge.writes (cycle s h) q=true ->
 exists k,MatchSource.trace env s j q=Sent k.
Proof.
 induction j as [|j IH];intros L B W;[lia|].
 cbn [MatchSource.trace]. destruct (MatchFtqEdge.writes (cycle s j) q) eqn:X.
 - destruct j;[lia|destruct (allocated _ _ _ _ _ L X) as [k [_ W0]];now exists k].
 - destruct (Nat.eq_dec h j) as [->|D];[congruence|].
   exact (IH (DutEdge.previous _ _ _ _ L) ltac:(lia) W).
Qed.
Theorem sent init env s j i : DutTrace.legal init env s j ->
 written s j i -> exists k,MatchSource.provenance_at env s j i=Sent k.
Proof. intros L [h [B W]]. exact (recent _ _ _ _ _ _ L B W). Qed.
End FrontOrigin.
