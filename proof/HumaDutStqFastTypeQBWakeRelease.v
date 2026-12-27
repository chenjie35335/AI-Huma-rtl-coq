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

From Huma Require Import HumaDutLoadCore HumaDutReadRoute HumaDutCsrIrq HumaDutArbKill.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus HumaDutGuard HumaDutTrace.
Import Bus.
From Huma Require Import HumaDutStore.
Import NativeStore.
From Huma Require Import HumaDutStqFastTypeQBDTag.

From Huma Require Import HumaDutStqFastTypeQBWakeCompact HumaDutStqFastTypeQOrigin.
From Huma Require Import HumaDutStqFastTypeQBWakeDemand.
Module StqFastTypeQBWakeRelease.
Import StqFastTypeQBWakeDemand.
Lemma enabled d st b : observed d st -> (b<8)%nat ->
 let x:=entry b in flag st (id (src2 x))=true ->
 flag st (StqFastTypeQBWakeCompact.busy b)=false ->
 old st x=false /\ (asleep st (word st (StqFastTypeQBDTag.operand b))=false \/ flag st (id (pulse x))=true).
Proof.
 intros H I x U Y.
 destruct (pins _ I) as (R&_&E&A&P&V&W&D&B&C&J&G).
 fold x in R,E,A,P,V,W,D,B,C,J,G.
 pose proof (ArbKill.invert _ _ H _ _ _ _ _ B (tap_bit _ _ H _ _ _ P)) as L0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ C (tap_bit _ _ H _ _ _ (width_of _ _ _ D)) L0) as M.
 assert (O:ev d st (line_ x)=value 1 (Z.b2z (old st x))).
 { unfold line_,old. destruct (raw x) as [r|];[exact (tap_bit _ _ H _ _ _ W)|reflexivity]. }
 assert (S0:PhysicalGuard.read d st (id (any_ x))
              ((flag st (id (asked x)) && negb (flag st (id (pulse x)))) || old st x)).
 { apply (compute _ _ H _ _ _ _ _ _ J).
   unfold ev,RV.resize,RV.cast,op,node. cbn [evalExpr]. unfold ev in O. unfold PhysicalGuard.read in M.
   rewrite M,O. destruct (flag st (id (asked x)) && negb (flag st (id (pulse x)))),(old st x);reflexivity. }
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ G (tap_bit _ _ H _ _ _ A) S0) as F.
 rewrite <-R,(ReadRoute.bit_value _ _ _ _ F),U,andb_true_l,orb_false_iff,andb_false_iff,negb_false_iff in Y.
 rewrite (table _ _ _ _ H V D),E in Y. tauto.
Qed.
Theorem reason init env s j i :
 DutTrace.legal init env s (S j) -> (i<8)%nat -> StqFastTypeQOrigin.kind (fst(s(S j))) i=6 ->
 let st:=fst(s(S j)) in let x:=entry i in
 flag st (StqFastTypeQBWakeCompact.busy i)=false ->
 old st x=false /\ (asleep st (StqFastTypeQBDTag.tag s (S j) i)=false \/ flag st (id (pulse x))=true).
Proof.
 intros L I K. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 exact (enabled _ _ _ H I (used _ _ _ _ _ L I K)).
Qed.
End StqFastTypeQBWakeRelease.
