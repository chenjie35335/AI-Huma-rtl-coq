From Coq Require Import Decidable List ZArith Bool Lia PrimString.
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

From Huma Require Import HumaDutStqFastTypeQPlain.

From Huma Require Import HumaDutStateNextProducer.

From Huma Require Import HumaDutPipelineWriteDcl.
From Huma Require Import HumaDutPipelineWriteResource HumaDutPipelineWriteConflict.
From Huma Require Import HumaDutPipelineWriteFault.
Module PipelineWriteClass.
Import PipelineWriteResource StateNextProducer PipelineWriteFault.
Lemma finite (P:nat->Prop) (d:forall i,P i \/ ~P i) (xs:list nat):
 (exists i,In i xs /\ P i) \/ forall i,In i xs -> ~P i.
Proof.
 induction xs as [|a xs IH].
 - right. intros i H. contradiction.
 - destruct (d a) as [A|A].
   + left. exists a. split;[left;reflexivity|exact A].
   + destruct IH as [(i&I&H)|N].
     * left. exists i. split;[right;exact I|exact H].
     * right. intros i [<-|I];[exact A|exact (N i I)].
Qed.
Definition mixed st q i l:= pair st q i l /\ current st q i<>current st q l.
Lemma choose st q:
 (exists i l,mixed st q i l) \/ forall i l,pair st q i l -> current st q i=current st q l.
Proof.
 assert (D:forall i l,mixed st q i l \/ ~mixed st q i l).
 { intros i l. unfold mixed,pair,PipelineWriteDcl.returned.
   repeat first [apply Decidable.dec_and |apply Decidable.dec_not]; unfold decidable;
   try lia; match goal with |- ?x = ?y \/ _ => destruct (Bool.bool_dec x y); [left|right];assumption end. }
 set (ports:=seq 14 4).
 assert (F:forall i,(exists l,In l ports /\ mixed st q i l) \/
                   ~(exists l,In l ports /\ mixed st q i l)).
 { intro i. destruct (finite _ (D i) ports) as [H|H];[left;exact H|].
   right. intros (l&I&E). exact (H l I E). }
 destruct (finite _ F ports) as [(i&_&l&_&E)|N].
 - left. exists i,l. exact E.
 - right. intros i l P. destruct (Bool.bool_dec (current st q i) (current st q l)) as [E|E];[exact E|].
   exfalso. destruct (proj1 P) as (I&J&_).
   apply (N i);[apply in_seq;lia|]. exists l. split;[apply in_seq;lia|exact (conj P E)].
Qed.
Theorem classify init env s h p a n m x y :
 DutTrace.legal init env s h -> StqFastTypeQPlain.no_atomic s h -> (p<h)%nat -> a<>0 ->
 issued (fst(s p)) n a x -> issued (fst(s p)) m a y ->
 n=m /\ (x=y \/ mismatch s p n a x y \/ remaining env s p n a x y).
Proof.
 intros L N T A X Y.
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
 right. destruct (choose (fst(s(S j))) q) as [(i&l&H)|H].
 - left. exists j,q,i,l. exact (conj J (conj F H)).
 - right. exists j,q. refine (conj J (conj F (conj O (conj _ H)))).
   exact (trace _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S j) L ltac:(lia))
     ltac:(intros u b Z;apply N;lia) Q O).
Qed.
End PipelineWriteClass.
