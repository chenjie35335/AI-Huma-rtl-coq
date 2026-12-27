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

From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutPipelineWriteSpell HumaDutStqFastTypeQPlain HumaDutNpcDeepLdKeep
 HumaDutLdOwnerRead.
Import PipelineWriteSpell.
From Huma Require Import HumaDutPipelineWriteContest HumaDutLdOwnerUpdate.
Import PipelineWriteContest.
From Huma Require Import HumaDutStateNextProducer HumaDutNpcDeepLdAg.

From Huma Require Import HumaDutPipelineWriteMask.
From Huma Require Import HumaDutPipelineWriteDcl.
From Huma Require Import HumaDutPipelineWriteResource HumaDutPipelineWriteService
 HumaDutPipelineWriteBranch HumaDutPipelineWriteConflict HumaDutPipelineWriteRsPins
 HumaDutBus HumaDutLoadCore.
Module PipelineWriteFault.
Import Bus LoadLogic PipelineWriteResource StateNextProducer.
Definition current st q i :=
 pick st 4 (PipelineWriteRsPins.stamp i)=?word st (LdOwnerRead.ff q 3).
Definition pair st q i l := (14<=i<18 /\ 14<=l<18 /\ i<>l)%nat /\
 PipelineWriteDcl.returned st q i /\ PipelineWriteDcl.returned st q l.
Definition collision (s:nat->IFF) p n a x y q :=
 a<>0 /\ x<>y /\ mem_result (fst(s p)) n a x /\ mem_result (fst(s p)) n a y /\
 0<=q<64 /\ NpcDeepLdAg.sent (fst(s p)) q=true /\
 LdOwnerRead.index (fst(s p)) q=Z.of_nat n /\ NpcDeepLdKeep.state (fst(s p)) q=9.
(* Only the observed combination of a current and a stale hit is separated. *)
Definition mismatch (s:nat->IFF) p n a x y :=
 exists j q i l,p=S(S j) /\ collision s p n a x y q /\ pair (fst(s(S j))) q i l /\
 current (fst(s(S j))) q i<>current (fst(s(S j))) q l.
Definition demand env s q j:=exists k p i l t u,
 (14<=i<18 /\ 14<=l<18 /\ k<=u /\ u+5<=t /\ t+3<=p /\ p<=j)%nat /\
 blocked env s i q k p /\ claimed env s l q p /\ PipelineWriteMask.cancelled s k u q /\
 LdOwnerUpdate.allocated (fst(s t)) q=true /\
 PipelineWriteService.profile s u t q /\
 (flag (fst(s u)) 236994=true ->
   (List.length (PipelineWriteBranch.slots (fst(s u)) q)<6*(t-u-4))%nat).
Lemma trace init env s j q:DutTrace.legal init env s j -> StqFastTypeQPlain.no_atomic s j ->
 0<=q<64 -> exposure env s q j -> demand env s q j.
Proof.
 intros L N Q (k&p&i&l&t&u&T&B&C&A&K&R&W&D&Y&_).
 pose proof (proj1 (proj1 B)) as Z.
 exists k,p,i,l,t,u. refine (conj T (conj B (conj C (conj K (conj A (conj _ _)))))).
 - exact (PipelineWriteService.limit _ _ _ _ q u t L N Q ltac:(lia)
     (proj2 (proj2 (proj2 (proj2 B)) (S u) ltac:(lia))) A (proj1 K)).
 - intro M. exact (PipelineWriteBranch.budget _ _ _ _ q u t L N Q ltac:(lia) M Y).
Qed.
Definition remaining env s p n a x y:=exists j q,p=S(S j) /\ collision s p n a x y q /\
 exposure env s q (S j) /\ demand env s q (S j) /\
 forall i l,pair (fst(s(S j))) q i l ->
 current (fst(s(S j))) q i=current (fst(s(S j))) q l.
Theorem compare init env s h p a n m x y :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat -> a<>0 ->
 issued (fst(s p)) n a x -> issued (fst(s p)) m a y ->
 ~mismatch s p n a x y ->
 n=m /\ (x=y \/ remaining env s p n a x y).
Proof.
 intros L N T A X Y Ex.
 destruct (PipelineWriteResource.compare _ _ _ _ _ _ _ _ _ _ L N T A X Y) as [D E].
 split;[exact D|]. subst m. destruct (Z.eq_dec x y) as [B|B];[left;assumption|].
 destruct E as [E|(j&q&J&Q&V&I&W&O)];[contradiction|].
 pose proof (WbRobRetained.prefix _ _ _ _ (S p) L ltac:(lia)) as P.
 assert (R:StqFastTypeQPlain.no_atomic s (S p)) by (intros u b Z;apply N;lia).
 assert (F:collision s p n a x y q).
 { destruct X as [X|X],Y as [Y|Y].
   - exfalso. exact (B (PipelineWriteConflict.arithmetic _ _ _ _ _ _ _ _ _ P R X Y)).
   - exfalso. exact (PipelineWriteConflict.distinct _ _ _ _ _ _ _ _ _ P R X Y).
   - exfalso. exact (PipelineWriteConflict.distinct _ _ _ _ _ _ _ _ _ P R Y X).
   - exact (conj A (conj B (conj X (conj Y (conj Q (conj V (conj I W))))))). }
 right. exists j,q. refine (conj J (conj F (conj O (conj _ _)))).
 - exact (trace _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia))
     ltac:(intros u b Z;apply N;lia) Q O).
 - intros i l H. destruct (Bool.bool_dec (current (fst(s(S j))) q i) (current (fst(s(S j))) q l)) as [E|E].
   + exact E.
   + exfalso. apply Ex. exists j,q,i,l. exact (conj J (conj F (conj H E))).
Qed.
End PipelineWriteFault.
