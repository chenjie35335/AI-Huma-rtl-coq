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
From Huma Require Import HumaDutFrontOrigin HumaDutFrontTail HumaDutMatchFtqRead HumaDutMatchPath.
Module FrontSweep.
Import MatchFront MatchDecodeBus.
(* The count saturates at one full revolution. A redirect, reset or
   recovery restarts the interval, leaving older initialized rows intact. *)
Definition regular env s j:=powered (env j) && negb (flag (cycle s j) 89879) && negb (flag (cycle s j) 236994).
Fixpoint span env s j : Z:=
 match j with
 | O=>0
 | S k=>if regular env s k then Z.min 64 (span env s k+Z.b2z (MatchFtqBus.enabled (cycle s k))) else 0
 end.
Definition known s j q:=exists h,(0<h<j)%nat /\ MatchFtqEdge.writes (cycle s h) q=true.
Lemma extend s j q : known s j q -> known s (S j) q.
Proof. intros [h [B W]]. exists h. split;[lia|exact W]. Qed.
Lemma covers init env s j :
 DutTrace.legal init env s j ->
 forall a,0<a<=span env s j -> known s j ((tail (cycle s j)-a) mod 64).
Proof.
 induction j as [|j IH];intros L a A;[cbn [span] in A;lia|].
 pose proof (DutEdge.previous _ _ _ _ L) as P. specialize (IH P).
 cbn [span] in A. destruct (regular env s j) eqn:D;[|lia].
 unfold regular in D. apply andb_true_iff in D as [D X]. apply andb_true_iff in D as [R F].
 apply negb_true_iff in F,X.
 pose proof (FrontTail.update _ _ _ _ L) as T.
 change (tail (cycle s (S j))=if powered (env j) then FrontTail.next (cycle s j) else 0) in T.
 unfold FrontTail.next in T. rewrite R,F,X in T.
 rewrite T,Zminus_mod_idemp_l by lia.
 destruct (MatchFtqBus.enabled (cycle s j)) eqn:W.
 - change (Z.b2z true) with 1 in *.
   destruct (Z.eq_dec a 1) as [->|N].
   + exists j. split.
     * destruct j as [|j];[|lia]. destruct P as (m & ins & outs & rows & _ & _ & _ & _ & _ & [_ Z] & _).
       unfold powered,flag,word in R. change (sfind 2 (env O)=value 1 0) in Z. rewrite Z in R. discriminate.
     * destruct (Frame.at_edge _ _ _ _ P) as [d H].
       pose proof (proj1 (PhysicalPc.get _ _ H 255825 6 862 1093 ltac:(vm_compute;auto))) as B.
       unfold MatchFtqEdge.writes. rewrite W,Z.add_simpl_r,Z.mod_small by exact B. now rewrite Z.eqb_refl.
   + replace (tail (cycle s j)+1-a) with (tail (cycle s j)-(a-1)) by lia.
     apply extend. apply IH;lia.
 - change (Z.b2z false) with 0 in *. rewrite Z.add_0_r. apply extend. apply IH;lia.
Qed.
Definition full env s j :=exists t,(t<=j)%nat /\ span env s t=64.
Theorem saturated init env s j :
 DutTrace.legal init env s j -> full env s j ->
 forall q,0<=q<64 -> known s j q.
Proof.
 intros L [t [T E]] q Q.
 pose proof (MatchPath.earlier _ _ _ _ t L T) as P.
 set (x:=tail (cycle s t)).
 pose proof (Z.mod_pos_bound (q-x) 64 ltac:(lia)) as B.
 pose proof (covers _ _ _ _ P (64-(q-x) mod 64) ltac:(lia)) as K.
 fold x in K.
 assert (I:(x-(64-(q-x) mod 64)) mod 64=q).
 { pose proof (Z.div_mod (q-x) 64 ltac:(lia)).
   replace (x-(64-(q-x) mod 64)) with (q+(-1-(q-x)/64)*64) by lia.
   rewrite Z.mod_add,Z.mod_small by lia. reflexivity. }
 rewrite I in K. destruct K as [h [A W]]. exists h. split;[lia|exact W].
Qed.
Theorem all_slots init env s j : DutTrace.legal init env s j -> full env s j ->
 forall i,(i<8)%nat -> exists k,MatchSource.provenance_at env s j i=Sent k.
Proof.
 intros L F i I. destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 apply (FrontOrigin.sent _ _ _ _ _ L).
 exact (saturated _ _ _ _ L F _ (proj1 (MatchFtqRead.read _ _ _ H U I))).
Qed.
End FrontSweep.
