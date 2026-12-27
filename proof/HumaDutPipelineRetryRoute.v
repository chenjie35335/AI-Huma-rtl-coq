From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import ReadZero LoadLogic.
From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutArbKill.

From Huma Require Import HumaDutPipelineWriteBits HumaDutPipelineWriteReq HumaDutPipelineWriteValid
 HumaDutPipelineWriteAgain HumaDutPipelineWriteFeedback.
Import PipelineWriteBits PipelineWriteReq PipelineWriteValid.
From Huma Require Import HumaDutPipelineRetryPins HumaDutPipelineRetryCompare.
From Huma Require Import HumaDutPipelineRetryEntry.
Import PipelineRetryPins PipelineWriteFeedback PipelineRetryEntry.
Module PipelineRetryRoute.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma combine k a b x y:drives k 1 (VExprBinOp VBinLOr (op a) (op b)) ->
 PhysicalGuard.read d st (id a) x -> PhysicalGuard.read d st (id b) y ->
 PhysicalGuard.read d st (id k) (x||y).
Proof.
 intros D U V. apply (Frame.compute _ _ H _ _ _ _ _ _ D).
 unfold ev,op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in U,V.
 rewrite U,V. destruct x,y;reflexivity.
Qed.
Definition open_ i:=negb (fresh st i) && negb (flag st (id (blocked (lane i)))).
Definition old i:=open_ i && waiting st i.
Definition new_ i:=open_ i && negb (old i) && issue st i.
Lemma selection i:(14<=i<18)%nat ->
 flag st (id (parked (row i)))=old i /\ flag st (id (useNew (wires i)))=new_ i /\
 flag st (id (key i))=negb (old i || new_ i) /\
 flag st (id (request (wires i)))=(fresh st i || old i || new_ i).
Proof.
 intro I. destruct (verified _ I) as (B&X&Y&Z0&D&C&U&K&_).
 destruct (PipelineWriteAgain.verify _ I) as (_&_&_&_&_&_&_&_&A&_&_&_&_&P&_).
 destruct (PipelineWriteReq.checked _ I) as (_&_&_&_&_&_&_&_&V&_).
 destruct (PipelineWriteFeedback.verify _ I) as (_&R&L&N&_&T).
 pose proof (tap_bit _ _ H _ _ _ (width_of _ _ _ V)) as F.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ X F) as X0.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ Y (tap_bit _ _ H _ _ _ B)) as Y0.
 pose proof (logical _ _ H _ _ _ _ _ Z0 X0 Y0) as E.
 pose proof (logical _ _ H _ _ _ _ _ P E (tap7 _ _ _ _ H I A)) as P0.
 pose proof (logical _ _ H _ _ _ _ _ C E (ArbKill.invert _ _ H _ _ _ _ _ D P0)) as C0.
 pose proof (logical _ _ H _ _ _ _ _ N C0 (tap_bit _ _ H _ _ _ T)) as N0.
 exact (conj (ReadRoute.bit_value _ _ _ _ P0) (conj (ReadRoute.bit_value _ _ _ _ N0)
  (conj (ReadRoute.bit_value _ _ _ _ (ArbKill.invert _ _ H _ _ _ _ _ K (combine _ _ _ _ _ U P0 N0)))
   (ReadRoute.bit_value _ _ _ _ (combine _ _ _ _ _ R (combine _ _ _ _ _ L F P0) N0))))).
Qed.
Lemma empty i:(14<=i<18)%nat -> pending st i=false ->
 flag st (id (key i))=true /\ flag st (id (request (wires i)))=fresh st i.
Proof.
 intros I W. unfold pending in W. destruct (proj1 (orb_false_iff _ _) W) as [A B].
 destruct (selection _ I) as (_&_&U&V). rewrite U,V. unfold new_,old. rewrite A,B,!andb_false_r,!orb_false_r. split;reflexivity.
Qed.
Lemma winner i:(14<=i<18)%nat -> no_block st i -> fresh st i=false -> first st i ->
 PipelineRetryCompare.lowest st i /\ flag st (id (request (wires i)))=true.
Proof.
 intros I B F [W M]. split.
 - split;[|intros j J;exact (proj1 (empty j ltac:(lia) (M _ J)))].
   destruct (selection _ I) as (_&_&U&_). rewrite U. unfold new_,old,open_. unfold no_block in B. rewrite B,F.
   unfold pending in W. destruct (waiting st i),(issue st i);try reflexivity;discriminate.
 - destruct (selection _ I) as (_&_&_&V). rewrite V. unfold new_,old,open_. unfold no_block in B. rewrite B,F.
   unfold pending in W. destruct (waiting st i),(issue st i);try reflexivity;discriminate.
Qed.
Lemma granted i:(14<=i<18)%nat -> flag st 185496=false -> no_block st i -> fresh st i=false ->
 first st i -> flag st (id (grant (lane i)))=true.
Proof.
 intros I NF B F W. destruct (winner _ I B F W) as [Y E].
 destruct (verified _ I) as (_&_&_&_&_&_&_&_&A&D&K&T&U&_).
 destruct wiring as [M [J [Z0 _]]].
 destruct (PipelineWriteFeedback.verify _ I) as (_&R&_).
 pose proof (logical _ _ H _ _ _ _ _ Z0 (tap_bit _ _ H _ _ _ M) (tap_bit _ _ H _ _ _ J)) as V.
 pose proof (logical _ _ H _ _ _ _ _ D V (tap_bit _ _ H _ _ _ A)) as Q.
 pose proof (logical _ _ H _ _ _ _ _ T (tap_bit _ _ H _ _ _ (width_of _ _ _ R))
    (ArbKill.invert _ _ H _ _ _ _ _ K Q)) as S.
 pose proof (PipelineRetryCompare.mux i 5 I ltac:(lia)) as [X _].
 rewrite (ReadRoute.bit_value _ _ _ _ (logical _ _ H _ _ _ _ _ U S (tap_bit _ _ H _ _ _ (width_of _ _ _ X)))).
 change (flag st (id fill)=false) in NF.
 rewrite NF,E,(PipelineRetryCompare.passes _ _ H i 5 I ltac:(lia) Y). reflexivity.
Qed.
End Circuit.
End PipelineRetryRoute.
