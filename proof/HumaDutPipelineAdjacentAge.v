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
From Huma Require Import HumaDutEdge HumaDutRobDoneBase.

From Huma Require Import HumaDutWbRobEnqueue HumaDutRobDoneEnqueue HumaDutRobDoneHistory.

From Huma Require Import HumaDutWbRobEnqueue.

From Huma Require Import HumaDutRobDoneHistory HumaDutStqFastTypeQBBirth.

From Huma Require Import HumaDutStqFastTypeQBOrder HumaDutStqFastTypeQRAge HumaDutStqFastTypeQRing
 HumaDutRobDoneCapacity.

From Huma Require Import HumaDutNpcDeepTagOrder HumaDutWbRobGeneration HumaDutRobDonePhysical 
 HumaDutFrontRetired HumaDutStqFastTypeQNoA HumaDutSharedIssue HumaDutRobDoneSpan
 HumaDutContNextGate HumaDutCsrPathIqOrdered HumaDutRetire.
From Huma Require Import HumaDutPipelineAdjacentRob HumaDutStqFastTypeQBNoKill HumaDutRobDoneTally HumaDutRobDoneOccupancy HumaDutRobDoneRecovery HumaDutMatchPath.
From Huma Require Import HumaDutPipelineAdjacentHead HumaDutPipelineAdjacentTag
 HumaDutLdOwnerOrigin HumaDutRobDoneAge HumaDutRobDoneAdvance HumaDutBus HumaDutPc.
Module PipelineAdjacentAge.
Import StqFastTypeQRing StqFastTypeQRAge StqFastTypeQBBirth RobCapacity NpcDeepTagOrder
 RobAdvance Bus.
Lemma stamp init env s q r a b :
 DutTrace.legal init env s q -> branch env s q r a b ->
 snd (LdOwnerOrigin.assigned (fst(s a)) b)*128+Z.of_nat r=
 (ext (fst(s q))+age (fst(s q)) r) mod 256.
Proof.
 induction q as [|q IH];intros L [C G];[destruct C;lia|].
 pose proof (proj1 C) as E.
 destruct (proj1 (proj2 C) q ltac:(lia)) as (K&F&R).
 pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct (StqFastTypeQRAge.advance _ _ _ _ _ L K F R) as [[[M [Y [U _]]] _] [X _]].
 rewrite (PipelineAdjacentHead.move _ _ _ _ L K F),Z.add_mod_idemp_l,<-Z.add_assoc,<-X by lia.
 destruct (Nat.eq_dec a q) as [B|B].
 - subst a. destruct (Frame.at_edge _ _ _ _ P) as [d H]. rewrite (fresh _ _ _ _ H Y U G).
   exact (PipelineAdjacentTag.tag _ _ _ _ H Y U G).
 - exact (IH P (conj (previous _ _ _ _ _ C ltac:(lia)) G)).
Qed.
Lemma older h x y:0<=x<128 -> 0<=y<128 ->
 (RobAge.before ((h+x) mod 256) ((h+y) mod 256)=true <-> y<x).
Proof.
 intros X Y. unfold RobAge.before. rewrite andb_true_iff,negb_true_iff,Z.eqb_neq,Z.ltb_lt.
 rewrite Zminus_mod_idemp_l,Zminus_mod_idemp_r by lia.
 replace (h+x-(h+y)) with (x-y) by lia.
 destruct (Z_le_dec y x).
 - rewrite (Z.mod_small (x-y) 256),(Z.mod_small (x-y) 128) by lia. lia.
 - replace ((x-y) mod 256) with (x-y+256) by
   (rewrite <-(Z.mod_small (x-y+256) 256 ltac:(lia)) at 1;
    replace (x-y+256) with (x-y+1*256) by lia;now rewrite Z.mod_add by lia). lia.
Qed.
Definition witness env (s:nat->IFF) j f i :=
 exists t m,WbRobGeneration.origin env s j (Z.to_nat (word (fst(s j)) i)) t m /\
 word (fst(s j)) f=snd (LdOwnerOrigin.assigned (fst(s(S t))) m).
Lemma packed init env s j f i : DutTrace.legal init env s j -> witness env s j f i ->
 let st:=fst(s j) in 0<=word st i ->
 RobAge.tag st f i=(ext st+age st (Z.to_nat (word st i))) mod 256.
Proof.
 intros L (t&m&O&E) st U. pose proof (stamp init env s j _ (S t) m L O) as B.
 unfold RobAge.tag. fold st in E,B. rewrite E. rewrite Z2Nat.id in B by lia. exact B.
Qed.
Theorem compare init env s j : DutTrace.legal init env s j ->
 witness env s j 236635 236636 -> witness env s j 236664 236665 ->
 let st:=fst(s j) in
 (RobAge.before (RobAge.left st) (RobAge.right st)=true <->
  age st (Z.to_nat(word st 236665))<age st (Z.to_nat(word st 236636))) /\
 (RobAge.before (RobAge.right st) (RobAge.left st)=true <->
  age st (Z.to_nat(word st 236636))<age st (Z.to_nat(word st 236665))).
Proof.
 intros L X Y st. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (proj1 (PhysicalPc.get d st H 236636 7 849 664 ltac:(vm_compute;auto))) as A.
 pose proof (proj1 (PhysicalPc.get d st H 236665 7 849 693 ltac:(vm_compute;auto))) as B.
 unfold RobAge.left,RobAge.right. unfold st in *.
 rewrite (packed _ _ _ _ _ _ L X (proj1 A)),(packed _ _ _ _ _ _ L Y (proj1 B)).
 split;apply older;unfold age;apply Z.mod_pos_bound;lia.
Qed.
End PipelineAdjacentAge.
