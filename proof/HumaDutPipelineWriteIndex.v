From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExLoadResponse.
From Huma Require Import HumaDutNpcDeepLdIqLsuHasData HumaDutNpcDeepLdIqLsuPort HumaDutExMulCapture HumaDutCapture.
Module PipelineWriteIndex.
Import NpcDeepLdIqLsuPort NpcDeepLdIqLsuHasData ExMulCapture.
Definition index i:=245569+11*(Z.of_nat i-14).
Definition route (i:nat):=match i with
 | 14%nat=>(L 245613 855 762,L 94271 526 796,L 245569 855 718,L 193206 120 142)
 | 15%nat=>(L 245614 855 763,L 94297 526 930,L 245580 855 729,L 193212 120 146)
 | 16%nat=>(L 245615 855 764,L 94322 526 936,L 245591 855 740,L 193219 120 150)
 | _=>(L 245616 855 765,L 94348 526 942,L 245602 855 751,L 177376 133 799)
 end.
Definition response st i:=pick st 6 (t (snd (route i)) 32 0).
Definition layout i:=let ' (((q,v),a),b):=route i in
 let sel:=fst (fst (fst (path i))) in
 id q=bank_id i /\ id a=index i /\ atwidth sel 1 /\ atwidth a 6 /\ proper 6 (t b 32 0) /\
 drives v 6 (VExprCond (op sel) (op a) (tap_expr 6 (t b 32 0))) /\ Capture.ff 6 (direct q 6) (direct v 6).
Lemma verify i:(14<=i<18)%nat -> layout i.
Proof.
 intro I. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];vm_compute;repeat constructor;discriminate.
Qed.
Lemma next init env s j i:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 word (fst(s(S j))) (bank_id i)=
 (if flag (fst(s j)) (selected i) then word (fst(s j)) (index i) else response (fst(s j)) i).
Proof.
 intros M I. destruct (DutEdge.at_edge _ _ _ _ M) as [d [H U]].
 pose proof (verify _ I) as W. unfold layout in W. unfold response,selected.
 destruct (route i) as [[[q v] a] b]. cbn [snd]. destruct W as (E&A&Q&B&P&D&F).
 rewrite <-E,<-A.
 pose proof (Capture.capture _ _ _ H U _ _ _ F) as K.
 change (word (fst(s(S j))) (id q)=word (fst(s j)) (id v)) in K.
 rewrite K. exact (ExLoadResponse.conditional _ _ H _ 6 _ _ _ _ _ _
  ltac:(lia) D (tap_bit _ _ H _ _ _ Q) (PhysicalPc.get _ _ H _ _ _ _ B)
  (good_tap _ _ H 6 _ ltac:(lia) P)).
Qed.
Theorem sampled init env s j i:DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 flag (fst(s j)) (selected i)=true ->
 word (fst(s(S j))) (bank_id i)=word (fst(s j)) (index i).
Proof. intros L I F. rewrite (next _ _ _ _ _ L I),F. reflexivity. Qed.
End PipelineWriteIndex.
