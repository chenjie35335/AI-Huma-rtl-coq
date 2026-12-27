From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.

From Huma Require Import HumaDutExLoadResponse.

From Huma Require Import HumaDutPipelineWriteReq.
Import PipelineWriteReq.
From Huma Require Import HumaDutTrace HumaDutEdge HumaDutCapture.
Import HumaNative.

From Huma Require Import HumaDutExMulCapture HumaDutPipelineWriteValid HumaDutPipelineWriteBits
 HumaDutPipelineWriteHold HumaDutNpcDeepLdIqS2Bank.
Import PipelineWriteBits PipelineWriteValid ExMulCapture.

Module NpcDeepLdIqS2Address.
Record pins:=P { pa:link; incoming:link; restored:link; req:link; nextA:link; nextD:link }.
Definition wires (i:nat):=match i with
|14%nat=>P (L 282284 788 16) (L 282284 788 16) (L 177576 804 187) (L 177577 804 280) (L 327358 818 734) (L 327356 815 327)
|15%nat=>P (L 282280 788 53) (L 282280 788 53) (L 177591 804 266) (L 177592 804 357) (L 327354 818 732) (L 327352 815 325)
|16%nat=>P (L 282276 788 59) (L 282276 788 59) (L 177605 804 271) (L 177606 804 360) (L 327349 818 730) (L 327347 815 323)
|_=>P (L 282272 795 186) (L 177404 810 69) (L 177621 811 332) (L 177622 811 422) (L 327345 818 728) (L 327342 815 321)
end.
Definition pl12 i:=L (245571+11*(Z.of_nat i-14)) 855 (720+11*(i-14))%nat.
Definition addr i:=L (271489+Z.of_nat i-14) 874 (237+(i-14))%nat.
Definition hold i:=L (271453+Z.of_nat i-14) 874 (201+(i-14))%nat.
Definition refill:=L 185266 106 471.
Definition layout i:=let r:=wires i in
 atwidth (pa r) 32 /\ atwidth (incoming r) 32 /\ atwidth (addr i) 32 /\ atwidth (hold i) 32 /\
 drives (restored r) 32 (VExprCond (op (parked (row i))) (op (hold i)) (op (addr i))) /\
 drives (req r) 32 (VExprCond (op (gate (row i))) (op (incoming r)) (op (restored r))) /\
 drives (nextA r) 32 (VExprCond (tap_expr 1 (pf i)) (join 32 6 (op refill) (RV.lit 6 0)) (op (req r))) /\
 drives (nextD r) 32 (VExprCond (tap_expr 1 (line7 rise i)) (op (addr i)) (op (hold i))) /\
 Capture.ff 32 (direct (pl12 i) 32) (direct (pa r) 32) /\
 Capture.ff 32 (direct (addr i) 32) (direct (nextA r) 32) /\
 Capture.ff 32 (direct (hold i) 32) (direct (nextD r) 32) /\
 NpcDeepLdIqS2Bank.field i=t (req r) 32 6.
Lemma verified i:(14<=i<18)%nat -> layout i.
Proof.
 intro I. assert (i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) as [->|[->|[->| ->]]] by lia;
 vm_compute;repeat constructor;discriminate.
Qed.
Definition request st i:=word st (id (req (wires i))).
Definition queued st i:=word st (id (addr i)).
Definition pending st i:=word st (id (hold i)).
Definition physical st i:=word st (id (pl12 i)).
Lemma bank st i:(14<=i<18)%nat ->
 NpcDeepLdIqS2Bank.bank st i=bitSlice (request st i) 6 10.
Proof.
 intro I. destruct (verified _ I) as (_&_&_&_&_&_&_&_&_&_&_&K).
 unfold NpcDeepLdIqS2Bank.bank. rewrite K. reflexivity.
Qed.
Lemma parked_next init env s j i: DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 pending (fst(s(S j))) i=if start (fst(s j)) i then queued (fst(s j)) i else pending (fst(s j)) i.
Proof.
 intros L I. destruct (verified _ I) as (_&_&A&B&_&_&_&D&_&_&C&_).
 destruct (PipelineWriteHold.verify _ I) as (_&_&_&_&_&_&_&_&_&_&P&_).
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]].
 transitivity (word (fst(s j)) (id (nextD (wires i)))).
 - exact (Capture.capture _ _ _ H U _ _ _ C).
 - exact (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) D
   (tap7 _ _ _ _ H I P) (PhysicalPc.get _ _ H _ _ _ _ A) (PhysicalPc.get _ _ H _ _ _ _ B)).
Qed.
Lemma physical_next init env s j i: DutTrace.legal init env s (S j) -> (14<=i<18)%nat ->
 physical (fst(s(S j))) i=word (fst(s j)) (id (pa (wires i))).
Proof.
 intros L I. destruct (verified _ I) as (_&_&_&_&_&_&_&_&C&_).
 destruct (DutEdge.at_edge _ _ _ _ L) as [d [H U]]. exact (Capture.capture _ _ _ H U _ _ _ C).
Qed.
Lemma request_data d st i:observed d st -> (14<=i<18)%nat ->
 request st i=if flag st (id (gate (row i))) then word st (id (incoming (wires i)))
  else if flag st (id (parked (row i))) then pending st i else queued st i.
Proof.
 intros H I. destruct (verified _ I) as (_&V&A&B&E&D&_).
 destruct (checked _ I) as (_&_&_&_&_&Y&_&_&W&_).
 unfold request. rewrite (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) D
  (tap_bit _ _ H _ _ _ (width_of _ _ _ W)) (PhysicalPc.get _ _ H _ _ _ _ V) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ E))),
  (ExLoadResponse.conditional _ _ H _ 32 _ _ _ _ _ _ ltac:(lia) E
   (tap_bit _ _ H _ _ _ Y) (PhysicalPc.get _ _ H _ _ _ _ B) (PhysicalPc.get _ _ H _ _ _ _ A)). reflexivity.
Qed.
End NpcDeepLdIqS2Address.
