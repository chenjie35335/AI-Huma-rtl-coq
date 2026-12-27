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
From Huma Require Import HumaDutEdge.
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutExDiv.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineWakeDivIssue HumaDutExDivSign.
From Huma Require Import HumaDutPipelineWakeInput HumaDutNpcDeepLdIqDeny.
From Huma Require Import HumaDutPipelineWakeRun HumaDutPipelineWakeDivAge.
From Huma Require Import HumaDutPipelineWakeComb.
From Huma Require Import HumaDutPipelineWakeAdvance HumaDutPipelineWakeDivOwner
 HumaDutStqFastTypeQPlain HumaDutCsrPathIqPairUnique HumaDutCsrPathIqPairSource
 HumaDutStqFastTypeQBWakeStart HumaDutPipelineJoint.
From Huma Require Import HumaDutPipelineWakeOverlap HumaDutRobDoneSurvivor HumaDutNpcDeepLifeWindow
 HumaDutRobDoneOrigin HumaDutStateNextLocal HumaDutStqFastTypeQBKeep.
Module PipelineWakeLast.
Import ExDiv ExDivSign NpcDeepLdIqDeny PipelineWakeInput WbRobRetained.
Lemma protected init env s p k b r v n :
 DutTrace.legal init env s (S(S k)) -> StqFastTypeQPlain.no_atomic s (S(S k)) ->
 k=(p+16)%nat -> PipelineWakeDivAge.history env s r k p (unit b) ->
 PipelineWakeDivIssue.dest (fst(s p)) (unit b)=v -> StqFastTypeQBWakeStart.owner s (S k) v n ->
 DutTrace.signal (env (S k)) reset_n_id 1 1 -> flag (fst(s(S k))) 89879=false ->
 sel (fst(s k)) (kill (lane b))=false /\
 (StateNextLocal.in_window (fst(s(S(S k)))) n -> sel (fst(s(S k))) (kill (lane b))=false).
Proof.
 intros L N T H V [[Res Eq] _] R1 Cl1.
 pose proof (DutEdge.previous _ _ _ _ L) as P1.
 pose proof (DutEdge.previous _ _ _ _ P1) as P.
 pose proof (CsrPathIqPairSource.active env s (S k) n Res) as [D [Y _]].
 destruct (RobOrigin.back _ _ _ _ _ P1 D) as [R [Cl _]].
 pose proof (StqFastTypeQBKeep.power _ R) as Power.
 assert (NZ:v<>0) by (rewrite <-Eq;exact Y).
 destruct (PipelineWakeDivOwner.detail init env s k p (unit b) r v P
   (PipelineJoint.plain s (S(S k)) k N ltac:(lia)) Power NZ H V T) as (m&[[Before Tag] _]&A&F&Un).
 destruct (CsrPathIqPairUnique.next init env s (S(S k)) k m n L N ltac:(lia)
  Power (StqFastTypeQBKeep.power _ R1) Before Res (eq_trans Tag (eq_sym Eq))) as [-> Hold].
 pose proof (proj1 (PipelineWakeAdvance.start init env s p k b r P T H)) as Ac.
 pose proof (PipelineWakeAdvance.alive init env s p k b r P T H) as Safe.
 destruct H as [I [G Steps]].
 assert (No:forall j,(S p<j<k)%nat -> sel (fst(s j)) (accept (lane b))=false).
 { intros j J. pose proof (prefix _ _ _ _ j P ltac:(lia)) as Q.
   pose proof (proj1 (PipelineWakeRun.loop _ _ _ j (S p) b Q ltac:(lia) Ac
      ltac:(intros z Z;exact (proj1 (Steps z ltac:(lia)))) ltac:(intros;apply Safe;lia))) as Busy.
   destruct (Frame.at_edge _ _ _ _ Q) as [d E].
   rewrite (proj1 (PipelineWakeComb.control _ _ _ E (checked b))),Busy,(Safe j J),andb_false_r. reflexivity. }
 assert (U:unallocated s p (S k) n) by (intros x X;destruct (Nat.eq_dec x k) as [->|];[exact Hold|apply Un;lia]).
 assert (K:sel (fst(s k)) (kill (lane b))=false).
 { exact (PipelineWakeOverlap.unhurt init env s p k b n P1 (PipelineJoint.plain s (S(S k)) (S k) N ltac:(lia))
    ltac:(lia) (proj1 D) G A F U D Ac ltac:(intros j J; exact (proj1 (Steps j J))) No Cl). }
 split;[exact K|]. intro W.
 pose proof (NpcDeepLifeWindow.occupied _ _ _ _ _ L ltac:(lia) (proj2 D) (proj1 D)) as Hold1.
 refine (PipelineWakeOverlap.unhurt init env s p (S k) b n L N ltac:(lia) (proj1 D) G A F _
    (conj (proj1 D) (proj1 (RobSurvivor.member _ _ (proj1 D)) W)) Ac _ _ Cl1).
 - intros x X. destruct (Nat.eq_dec x (S k)) as [->|];[exact Hold1|apply U;lia].
 - intros j J. destruct (Nat.eq_dec j k) as [->|];[exact Power|exact (proj1 (Steps j ltac:(lia)))].
 - intros j J. destruct (Nat.eq_dec j k) as [->|];[|apply No;lia].
   pose proof (proj1 (PipelineWakeRun.loop _ _ _ k (S p) b P ltac:(lia) Ac
      ltac:(intros z Z;exact (proj1 (Steps z ltac:(lia)))) Safe)) as Busy.
   destruct (Frame.at_edge _ _ _ _ P) as [d E].
   rewrite (proj1 (PipelineWakeComb.control _ _ _ E (checked b))),Busy,K,andb_false_r. reflexivity.
Qed.
End PipelineWakeLast.
