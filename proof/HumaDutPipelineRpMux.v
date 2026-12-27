From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExLoadMux.

From Huma Require Import HumaDutPipelineL1Bus.

From Huma Require Import HumaDutPipelineRpPins HumaDutPipelineRpGate.
Module PipelineRpMux.
Import PipelineRpPins PipelineRpGate PipelineL1Bus.
Fixpoint block (w:Z) (dest src:nat->link) i k:=
 match k with O=>Lit w 0|S j=>Sel (dest j) (matches i j) (Wire w (ExLoadMux.direct (src j) w)) (block w dest src i j) end.
Definition ask i:=block 1 (take_mux i) (grants i) i 4.
Definition idxs i:=block 6 (index_mux i) pick_ix i 4.
Lemma cert i:(0<i<4)%nat -> checked (ask i) /\ checked (idxs i).
Proof.
 intro I. assert (i=1%nat \/ i=2%nat \/ i=3%nat) as [->|[->| ->]] by lia;
  vm_compute;repeat constructor;discriminate.
Qed.
Lemma wiring i:(0<i<4)%nat ->
 taken i=take_mux i 3 /\ next_addr i=index_mux i 3.
Proof. intro I. assert (i=1%nat \/ i=2%nat \/ i=3%nat) as [->|[->| ->]] by lia;split;reflexivity. Qed.
Lemma outputs st i k:
 val st (block 1 (take_mux i) (grants i) i k)=1 ->
 exists j,(j<k)%nat /\ flag st (id (matches i j))=true /\ flag st (id (grants i j))=true /\
 val st (block 6 (index_mux i) pick_ix i k)=word st (id (pick_ix j)).
Proof.
 induction k as [|k IH];[discriminate|].
 cbn [block val]. destruct (flag _ _) eqn:M.
 - intro X. exists k. split;[lia|]. split;[exact M|]. split;[apply Z.eqb_eq;exact X|reflexivity].
 - intros X. destruct (IH X) as (j&J&G). exists j;split;[lia|exact G].
Qed.
Lemma decision d st i:observed d st -> (i<4)%nat -> flag st (id (taken i))=true ->
 exists j,(j<4)%nat /\ slot st i j /\ accept st j /\ word st (id (next_addr i))=addr st j.
Proof.
 intros H I F. destruct i as [|i].
 - destruct (granted _ _ H O O I I ltac:(auto) F) as [A G].
   exists O. exact (conj I (conj (conj A eq_refl) (conj G eq_refl))).
 - assert (Y:(0<S i<4)%nat) by lia. destruct (wiring _ Y) as [A B].
   rewrite A in F. apply Z.eqb_eq in F. rewrite B.
   destruct (cert _ Y) as [U V].
   unfold ask in U;unfold idxs in V;cbn [block] in U,V.
   rewrite (value_at _ _ _ _ _ _ H U) in F. rewrite (value_at _ _ _ _ _ _ H V).
   destruct (outputs st (S i) 4 F) as (j&J&M&G&W).
   rewrite (rank d st H _ _ Y J) in M. apply Z.eqb_eq in M.
   destruct (granted _ _ H _ _ I J ltac:(lia) G) as [K T].
   exists j. split;[exact J|]. split;[exact (conj K M)|]. split;[exact T|].
   transitivity (word st (id (pick_ix j)));[exact W|]. do 4 (destruct j;[reflexivity|]);lia.
Qed.
End PipelineRpMux.
