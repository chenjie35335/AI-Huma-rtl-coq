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
From Huma Require Import HumaDutLoadCore.
Import LoadLogic.

From Huma Require Import HumaDutSelect HumaDutBus HumaDutStq HumaDutStqUpdate HumaDutStqWrite
 HumaDutPack HumaDutLdOwnerPins HumaDutLdOwnerUpdate HumaDutExLoadAgPins HumaDutExLoadArray
 HumaDutLoadAddress.
Import Select Bus Stq StqUpdate StqWrite Pack LoadLogic LdOwnerPins LdOwnerUpdate ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.

From Huma Require Import HumaDutInput.

From Huma Require Import HumaDutStore.
Import NativeStore.
From Huma Require Import HumaDutPipelineLoadPaPins.
From Huma Require Import HumaDutFrame.
Import Frame.
Module PipelineLoadPaSelect.
Import PipelineLoadPaPins.
Definition hit st q := (grab st (tl q) 34 1=?1).
Definition addr st q := grab st (tl q) 1 32.
Definition selected st q:=let t:=route q in
 if hit st q then parts 1 (grab st (tl q) 0 33) 1 33 else
 parts (grab st (gate t) 0 33) (word st (id (mmio q))) 33 1.
Lemma selected_wire start env snapshots j q :
 DutTrace.legal start env snapshots j -> 0<=q<64 ->
 let st:=fst (snapshots j) in allocated st q=false ->
 word st (id (extra (route q)))=selected st q.
Proof.
 intros L B st F. destruct (DutInput.at_edge _ _ _ _ L) as [d [H [X D]]].
 destruct (PipelineLoadPaPins.pins _ B) as (I&Y&Z&P&Q).
 destruct (D _ _ _ I) as [v [R E]].
 assert (N:good d st 34 (ref (unused_pa q)) v).
 { exact (conj R (eq_trans (X _ _ _ I) E)). }
 destruct (LdOwnerPins.valid _ B) as [A _].
 pose proof (ExLoadAgPins.valid _ B) as T. unfold ExLoadAgPins.test in T.
 destruct T as (_&_&_&_&_&_&_&_&_&_&_&_&G&_).
 pose proof (StqWrite.fragment _ _ H _ 35 34 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Y)
    as [Range Seen].
 assert (S:ev d st (slice (tl q) 35 34 1)=value 1 (Z.b2z (hit st q))).
 { fold st in Seen,Range. rewrite Seen. unfold hit. change (0<=grab st (tl q) 34 1<2) in Range.
   destruct (grab st (tl q) 34 1=?1) eqn:T.
   - apply Z.eqb_eq in T. rewrite T. reflexivity.
   - apply Z.eqb_neq in T. replace (grab st (tl q) 34 1) with 0 by lia. reflexivity. }
 assert (U:good d st 34 (ref (new_pa q)) (selected st q)).
 { unfold selected. pose proof (LoadAddress.combine d st 1 33 (RV.lit 1 1) _ 1 _
      ltac:(lia) ltac:(lia) ltac:(split;[lia|reflexivity])
      (StqWrite.fragment d st H _ 35 0 33 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Y)) as J.
   pose proof (LoadAddress.combine d st 33 1 _ _ _ _ ltac:(lia) ltac:(lia)
      (StqWrite.fragment d st H _ 75 0 33 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) G)
      (StqWrite.full d st H _ 1 ltac:(lia) Z)) as K.
   destruct J as [J1 J2]. destruct K as [K1 K2].
   split;[destruct (hit st q);assumption|].
   apply (Frame.compute _ _ H _ _ _ _ _ _ P).
   apply resize_same;[lia|destruct (hit st q);assumption|].
   unfold merged,ev. cbn [evalExpr]. unfold ev in S,J2,K2. unfold st in S,J2,K2.
   replace (1+33) with 34 in J2 by reflexivity. replace (33+1) with 34 in K2 by reflexivity. rewrite S,J2,K2. fold st. destruct (hit st q);reflexivity. }
 pose proof (Stq.result _ _ H _ _ _ _ Q (proj2 (mux _ _ H _ _ _ _ _ _ _ _ _ _ Q
    ltac:(lia) (StqWrite.flagbit _ _ H _ A) N U))) as V.
 unfold allocated in F. unfold st in F |- *. rewrite V,F. reflexivity.
Qed.
End PipelineLoadPaSelect.
