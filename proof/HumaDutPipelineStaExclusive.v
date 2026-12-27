From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import Bus ReadZero Pack Select.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchFtqLogic.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutGprIqOneHot HumaDutGprIqLayout.
From Huma Require Import HumaDutCsrPathRowRead.
From Huma Require Import HumaDutMatchFtqEdge HumaDutGprIqOneHot HumaDutMatchFtqLogic.

From Huma Require Import HumaDutTrace HumaDutMatchPath HumaDutStqStaStage
 HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoIssue HumaDutStqFastTypeAmoCause
 HumaDutStqFastTypeQBWidthSelect HumaDutStqFastTypeQBWidthOneHot
 HumaDutStqFastTypeQBWidthHistory HumaDutStqFastTypeQBWidthCompact
 HumaDutStqFastTypeQBSinglePort HumaDutStqFastTypeQBPayloadAge.
Module PipelineStaExclusive.
Import ReadZero MatchFtqBus StqFastTypeQBWidthSelect StqFastTypeQBWidthOneHot.
Import StqFastTypeQBWidthHistory StqFastTypeQBPayloadAge StqFastTypeAmoCause.
Definition taken l:=nth l [L 26935 145 9; L 26952 179 10] (L 0 0 0).
Definition prev l:=match l with O=>RV.lit 64 0 | S p=>op (taken p) end.
Definition pin l:=nth l [L 26945 156 1007; L 26964 190 541] (L 0 0 0).
Definition ingress:=L 26963 121 197.
Lemma cert l : (l<2)%nat ->
 atwidth (issue l) 64 /\ atwidth (taken l) 64 /\ atwidth ingress 64 /\
 drives (source (S l)) 64 (VExprBinOp VBinBAnd (op ingress) (op (pin l))) /\
 drives (taken l) 64 (VExprBinOp VBinBOr (prev l) (op (issue l))) /\
 drives (pin l) 64 (VExprUniOp VUniNeg (RV.resize 64 (op (taken l)))).
Proof. intro J. do 2 (destruct l;[vm_compute; repeat split|]);lia. Qed.
Section Step.
Variables d st:State.
Hypothesis H:observed d st.
Definition val a:=word st (id a).
Definition prior l:=match l with O=>0 | S p=>val (taken p) end.
Lemma update l : (l<2)%nat -> val (taken l)=Z.lor (prior l) (val (issue l)).
Proof.
 intro J. destruct (cert _ J) as (A&_&_&_&C&_).
 assert (X:good d st 64 (prev l) (prior l)).
 { destruct l;[cbn [prior];split;[lia|reflexivity]|exact (PhysicalPc.get _ _ H _ _ _ _ (proj1 (proj2 (cert l ltac:(lia)))) )]. }
 exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ C ltac:(lia)
   (set_bits _ _ 64 ltac:(lia) _ (op (issue l)) _ _ X (PhysicalPc.get _ _ H _ _ _ _ A)))).
Qed.
Lemma blocked l : (l<2)%nat -> val (source (S l))=
 Z.land (val ingress) (2^64-1-val (taken l)).
Proof.
 intro J. destruct (cert _ J) as (_&A&B&E&_&C).
 destruct (PhysicalPc.get _ _ H _ _ _ _ A) as [W V].

 assert (T:good d st 64 (RV.resize 64 (op (taken l))) (val (taken l))).
 { split;[exact W|]. exact (Pack.resize_same d st 64 (op (taken l)) _ ltac:(lia) W V). }
 pose proof (wiring _ _ H _ _ _ _ _ _ C ltac:(lia) (invert d st 64 _ _ T)) as R.
 exact (same _ _ _ _ _ (wiring _ _ H _ _ _ _ _ _ E ltac:(lia)
   (clear_bits _ _ 64 ltac:(lia) (op ingress) _ _ _ (PhysicalPc.get _ _ H _ _ _ _ B) R))).
Qed.
Lemma added l p i : (l<=p<2)%nat -> Z.testbit (val (issue l)) i=true ->
 Z.testbit (val (taken p)) i=true.
Proof.
 intros J A. induction p as [|p IH];rewrite update,Z.lor_spec by lia;apply orb_true_iff.
 - replace l with 0%nat in A by lia;auto.
 - destruct (Nat.eq_dec l (S p)) as [->|N];[auto|left;apply IH;lia].
Qed.
Lemma conflict l p i : (l<p<3)%nat -> (i<64)%nat ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoIssue.ports l) i ->
 StqFastTypeAmoTree.route st (StqFastTypeAmoIssue.ports p) i -> False.
Proof.
 intros J I X Y. destruct p as [|p];[lia|].
 pose proof (StqFastTypeQBWidthSelect.selected st (sel l) _ i ltac:(apply Nat2Z.is_nonneg)
  (read_masks l ltac:(lia)) X) as A.
 pose proof (StqFastTypeQBWidthSelect.selected st (sel (S p)) _ i ltac:(apply Nat2Z.is_nonneg)
  (read_masks (S p) ltac:(lia)) Y) as B.
 unfold sel in A,B. cbn [fst snd] in A,B.
 rewrite (StqFastTypeQBWidthOneHot.data _ _ (S p) H ltac:(lia)),Z.land_spec in B.
 apply andb_true_iff in B as [B _]. change (Z.testbit (val (source (S p))) (Z.of_nat i)=true) in B.
 rewrite blocked,Z.land_spec,MatchFtqEdge.invert_bit,(added l p _ ltac:(lia) A),andb_false_r in B by lia. discriminate.
Qed.
End Step.
Lemma injective p q : StqStaStage.member_port p -> StqStaStage.member_port q ->
 port p=port q -> p=q.
Proof. intros [<-|[<-|[<-|[]]]] [<-|[<-|[<-|[]]]];vm_compute;congruence. Qed.
Lemma unique start env s t k m p q :
 DutTrace.legal start env s m ->
 StqStaStage.member_port p -> trigger env s m p ->
 StqStaStage.member_port q -> trigger env s m q ->
 routed env s m p t k -> routed env s m q t k -> p=q.
Proof.
 intros L P _ Q _ (i&I&R&W) (j&J&T&U).
 pose proof (proj1 (earlier _ _ _ _ _ _ U)) as A.
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia))) as [d H].
 destruct W as [B [K (w&V&X&Y)]].
 destruct (proj2 (proj2 U)) as (v&Z&D&C).
 pose proof (StqFastTypeQBWidthCompact.selected_index _ _ H _ _ K V Y) as F.
 pose proof (StqFastTypeQBWidthCompact.selected_index _ _ H _ _ K Z C) as G.
 assert (w=v) by lia. subst v.
 pose proof (StqFastTypeQBSinglePort.unique _ _ _ _ _ H V I J X D) as O. subst i.
 destruct (Frame.at_edge _ _ _ _ L) as [d' H'].
 pose proof (proj1 (index _ P)) as Fp. pose proof (proj1 (index _ Q)) as Fq.
 apply (injective _ _ P Q).
 destruct (Nat.lt_trichotomy (port p) (port q)) as [Z1|[Z1|Z1]];[|exact Z1|].
 - contradiction (conflict _ _ H' (port p) (port q) j ltac:(lia) J R T).
 - contradiction (conflict _ _ H' (port q) (port p) j ltac:(lia) J T R).
Qed.
End PipelineStaExclusive.
