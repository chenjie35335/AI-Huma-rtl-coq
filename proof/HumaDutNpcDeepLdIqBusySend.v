From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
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
Import ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutLoadCore HumaDutReadRoute HumaDutCsrIrq HumaDutArbKill.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutGprPermitFlow HumaDutStateNextInput HumaDutStqWrite
 HumaDutRobDoneEnqueue HumaDutRobDoneTally.

From Huma Require Import HumaDutNpcDeepLdIqBusySet HumaDutCsrIrq HumaDutArbKill.
Module NpcDeepLdIqBusySend.
Import NpcDeepLdIqBusySet.
Definition wire0:=[(L 225487 440 613);(L 225490 455 296);(L 225493 457 27);(L 225496 457 53);(L 225499 457 79);(L 225503 457 105);(L 225506 457 131);(L 225509 457 157)].
Definition wire1:=[(L 225488 2 397);(L 225491 2 612);(L 225494 2 833);(L 225497 2 1060);(L 225500 2 1293);(L 225504 3 132);(L 225507 3 377);(L 225510 3 625)].
Definition wire2:=[(L 223706 436 949);(L 223729 453 8);(L 223748 455 297);(L 223767 455 298);(L 223786 455 299);(L 223807 455 300);(L 223826 455 301);(L 223847 455 302)].

Definition wi a i:=nth i a (L 0 0 0).
Lemma wires i : (i<8)%nat ->
 let a:=wi wire0 i in let b:=wi wire1 i in let c:=wi wire2 i in
 atwidth c 1 /\ id c=nth i RobTally.send 0 /\
 located 848 (862+35*i)%nat (235503+35*Z.of_nat i) 1 /\
 located 848 (879+35*i)%nat (235520+35*Z.of_nat i) 1 /\
 drives a 1 (VExprBinOp VBinLAnd (op c) (node (235503+35*Z.of_nat i))) /\
 drives b 1 (VExprUniOp VUniNot (node (235520+35*Z.of_nat i))) /\
 drives (en i) 1 (VExprBinOp VBinLAnd (op a) (op b)).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split|]);lia. Qed.
Lemma send d st i :
 observed d st -> RobEnqueue.active st i ->
 GprPermitFlow.rb st i=1 -> snd (StateNextInput.old st i)=0 -> flag st (id (en i))=true.
Proof.
 intros H [I A] P E. destruct (wires i I) as (B&C&D&F&G&J&K).
 pose proof (tap_bit _ _ H _ _ _ B) as W. rewrite C,(proj1 (andb_prop _ _ A)) in W.
 assert (Q:GprPermitFlow.ren i=235503+35*Z.of_nat i) by (do 8 (destruct i;[reflexivity|]);lia).
 change (StqWrite.cut (word st (GprPermitFlow.ren i)) 0 1=1) in P.
 rewrite Q,StqWrite.cut_zero,(Z.mod_small _ _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ D))) in P by lia.
 pose proof (tap_bit _ _ H _ _ _ D) as X. unfold flag in X. rewrite P in X.
 assert (Z:snd (StateNextInput.old st i)=word st (235520+35*Z.of_nat i)) by (do 8 (destruct i;[reflexivity|]);lia).
 rewrite Z in E. pose proof (tap_bit _ _ H _ _ _ F) as Y. unfold flag in Y. rewrite E in Y.
 rewrite <-C in W.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ true true G W X) as R.
 pose proof (ArbKill.invert _ _ H _ _ _ _ false J Y) as S.
 exact (ReadRoute.bit_value _ _ _ true (CsrIrq.land _ _ H _ _ _ _ _ true true K R S)).
Qed.
End NpcDeepLdIqBusySend.
