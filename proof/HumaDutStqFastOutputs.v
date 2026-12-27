From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqFastPins.
Import StqFastPins.
From Huma Require Import HumaDutStqFastMask HumaDutStqFastStrobe HumaDutStqFastAlign
 HumaDutStqFastBundle HumaDutStqTrace.
Module StqFastOutputs.
Import StqFastBundle.
(* Each exported array packs slot 0 at the MSB. These auxiliary aliases
   are distinct from the action flops sampled at the next edge. *)
Definition full st i := extract st id_u_core_huma_store_full_strb 5 i.
Definition strb st i := extract st id_u_core_huma_store_strb 4 i.
Definition aligned_data st i := extract st id_u_core_huma_store_aligned_data 32 i.
Definition mask st i := extract st id_u_core_huma_store_mask 32 i.
Lemma locate p w e : Stq.drives p w e -> at_pin p w.
Proof. unfold Stq.drives,at_pin,located. intros ->. split;reflexivity. Qed.
Lemma proper_all i : (i<8)%nat ->
 proper 32 (lead masked 32 None i) /\ proper 32 (lead shifted 32 None i) /\
 proper 5 (lead strobe 5 None i) /\ proper 4 (lead strobe 5 (Some 0) i).
Proof.
 intro I. destruct (StqFastPins.checked _ I) as
 (_ & _ & _ & _ & _ & _ & _ & S & A & _ & _ & _ & _ & _ & M).
 split;[exact (conj (locate _ _ _ M) eq_refl)|].
 split;[exact (conj (locate _ _ _ A) eq_refl)|].
 split;[exact (conj (locate _ _ _ S) eq_refl)|].
 split;[exact (locate _ _ _ S)|change (0<=0 /\ 0+4<=5 /\ 5<2^32);lia].
Qed.
Lemma aliases d st i :
 observed d st -> (i<8)%nat ->
 let p:=pins i in
 mask st i = word st (id (masked p)) /\ aligned_data st i = word st (id (shifted p)) /\
 full st i = word st (id (strobe p)) /\ strb st i = full st i mod 16.
Proof.
 intros H I p.
 split;[exact (reads _ _ _ _ _ _ _ H m ltac:(lia) (fun h B => proj1 (proper_all h B)) I)|].
 split;[exact (reads _ _ _ _ _ _ _ H a ltac:(lia) (fun h B => proj1 (proj2 (proper_all h B))) I)|].
 pose proof (reads _ _ _ _ _ _ _ H s ltac:(lia) (fun h B => proj1 (proj2 (proj2 (proper_all h B)))) I) as F.
 split;[exact F|]. unfold strb,full,id_u_core_huma_store_strb,id_u_core_huma_store_full_strb.
 rewrite (reads _ _ _ _ _ _ _ H lo ltac:(lia) (fun h B => proj2 (proj2 (proj2 (proper_all h B)))) I),F.
 change (bitSlice (word st (id (strobe p))) 0 4 = word st (id (strobe p)) mod 16).
 rewrite bitSlice_alt by lia. unfold bitSlice'. rewrite Z.div_1_r. reflexivity.
Qed.
Lemma pins_value d st i :
 observed d st -> routed d st -> (i<8)%nat ->
 let t:=StqLanes.get i in let f:=sizecode st t in let o:=Stq.addr st t mod 4 in
 mask st i = HumaStore.mask (HumaStore.width f) /\
 aligned_data st i = HumaStore.aligned_data f o (Stq.data st t) /\
 full st i = HumaStore.strb f o /\ strb st i = full st i mod 16.
Proof.
 intros H U I t f o. pose proof (StqLanes.checked i I) as V.
 pose proof (StqFastPins.checked i I) as P.
 destruct (aliases _ _ _ H I) as (M & A & S & L).
 rewrite M,A,S. rewrite S in L. pose proof (StqFastMask.mask _ _ H U _ _ V P) as X.
 pose proof (StqFastAlign.aligns _ _ _ _ H U V P) as Y.
 pose proof (StqFastStrobe.strobe_value _ _ H U _ _ V P) as Z.
 destruct P as (_ & _ & _ & _ & _ & _ & _ & D & G & _ & _ & _ & _ & _ & K).
 rewrite (Stq.result _ _ H _ _ _ _ K X),(Stq.result _ _ H _ _ _ _ G Y),(Stq.result _ _ H _ _ _ _ D Z).
 rewrite (Stq.result _ _ H _ _ _ _ D Z) in L. exact (conj eq_refl (conj eq_refl (conj eq_refl L))).
Qed.
Theorem on_trace start env snapshots j i :
 DutTrace.legal start env snapshots j -> (i<8)%nat ->
 let st:=fst (snapshots j) in let q:=StqTrace.qid st i in
 let f:=StqTrace.func st q in let o:=StqTrace.pa st q mod 4 in
 mask st i = HumaStore.mask (HumaStore.width f) /\
 aligned_data st i = HumaStore.aligned_data f o (StqTrace.operand st q) /\
 full st i = HumaStore.strb f o /\ strb st i = full st i mod 16.
Proof.
 intros L I st q f o.
 destruct (Stq.on_trace _ _ _ _ L) as [d [H U]].
 destruct (StqRead.read _ _ H U _ _ (StqTrace.cert _ I)) as [B R].
 fold st in B,R. fold (StqTrace.qid st i) in B,R.
 pose proof (fields _ B) as T. unfold StqArray.layout in T. rewrite !andb_true_iff in T.
 destruct T as [[[[[_ _] _] A] D] F].
 pose proof (pins_value _ _ _ H U I) as K. cbv zeta in K.
 unfold StqTrace.lane in R. fold st in K.
 unfold sizecode,Stq.addr,Stq.data in K.
 cbv [pick field offset key] in K. rewrite R in K.
 rewrite (field_value st _ _ _ _ 32 B A ltac:(lia) ltac:(lia)),
    (field_value st _ _ _ _ 32 B D ltac:(lia) ltac:(lia)),
    (field_value st _ _ _ _ 2 B F ltac:(lia) ltac:(lia)) in K.
 exact K.
Qed.
End StqFastOutputs.
