From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutBus.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.

Import Bus ReadZero.

From Huma Require Import HumaDutArbBus.
From Huma Require Import HumaDutNpcDeepLdIqLsuHasData HumaDutExMulCapture.

Module PipelineWriteL3.
Import NpcDeepLdIqLsuHasData ExMulCapture ArbBus.
Record pins:=Pins { f:link; v:link; m:link; n:link; l:link; a:link; r:link; h:link; e:link; k:link; d:link }.
Definition path (i:nat):=match i with
 | 14%nat=>Pins (L 94362 96 79) (L 94361 57 165) (L 94270 579 571) (L 94269 577 132)
   (L 94268 526 795) (L 94267 574 1017) (L 94266 342 85) (L 94265 573 23)
   (L 94264 570 42) (L 94263 130 79) (L 177367 128 2)
 | 15%nat=>Pins (L 94364 96 80) (L 94363 57 166) (L 94296 579 572) (L 94295 577 133)
   (L 94294 526 929) (L 94293 574 1018) (L 94292 351 45) (L 94290 573 24)
   (L 94289 570 43) (L 94288 130 81) (L 177369 128 3)
 | 16%nat=>Pins (L 94366 96 81) (L 94365 57 167) (L 94321 579 573) (L 94320 577 134)
   (L 94319 526 935) (L 94318 574 1019) (L 94317 357 46) (L 94316 573 25)
   (L 94315 570 44) (L 94314 130 83) (L 177372 128 4)
 | _=>Pins (L 94368 96 82) (L 94367 57 168) (L 94347 579 574) (L 94346 577 135)
   (L 94345 526 941) (L 94344 574 1020) (L 94343 360 196) (L 94342 573 26)
   (L 94341 570 45) (L 94339 158 215) (L 177375 133 798)
 end.
Definition rsok i:=id (e (path i)).
Definition mark i:=t (L 245617 855 766) 4 (Z.of_nat i-14).
Definition pin i:=direct (m (path i)) 1.
Definition bus:=Cat (Cat (Wire 1 (pin 17)) (Wire 1 (pin 16))) (Cat (Wire 1 (pin 15)) (Wire 1 (pin 14))).
Definition sel i:=fst (fst (fst (NpcDeepLdIqLsuHasData.path i))).
Definition layout i:=let p:=path i in
 id (f p)=94362+2*(Z.of_nat i-14) /\ proper 1 (mark i) /\ atwidth (v p) 1 /\
 drives (f p) 1 (la (tap_expr 1 (mark i)) (op (v p))) /\
 ArbBus.field bus (Z.of_nat i-14) 1=Some (Some (pin i)) /\
 drives (m p) 1 (VExprBinOp VBinLOr (op (sel i)) (op (n p))) /\ atwidth (sel i) 1 /\
 drives (n p) 1 (la (op (a p)) (op (l p))) /\ atwidth (l p) 1 /\
 drives (a p) 1 (la (op (h p)) (op (r p))) /\ atwidth (r p) 1 /\
 drives (h p) 1 (la (op (k p)) (op (e p))) /\ atwidth (e p) 1 /\ atwidth (k p) 1.
Lemma verify i:(14<=i<18)%nat -> layout i.
Proof.
 intro I. assert (A:i=14%nat \/ i=15%nat \/ i=16%nat \/ i=17%nat) by lia.
 destruct A as [->|[->|[->| ->]]];vm_compute;repeat constructor;discriminate.
Qed.
End PipelineWriteL3.
