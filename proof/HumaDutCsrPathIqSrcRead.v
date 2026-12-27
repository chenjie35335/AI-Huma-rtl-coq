From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutMatchExtract HumaDutMatchTree.

From Huma Require Import HumaDutGprOpIqPacket HumaDutGprOpIqRoute.

From Huma Require Import HumaDutCsrPathIqSrcFf.
From Huma Require Import HumaDutCsrPathIqSrc HumaDutCsrPathIqRs1 HumaDutGprOpIqTree HumaDutGprIqGrant HumaDutStqFastTypeQBDTag.
Module CsrPathIqSrcRead.
Import MatchTree MatchExtract CsrPathIqSrcFf.
Definition enables i:=nth i [276596;276530;276467;276406;276345;276283;276236;276178] 0.
Lemma pins i:(i<8)%nat ->
 let b:=GprOpIqTree.bus i in let a:=CsrPathIqRs1.ren i in let c:=StqFastTypeQBDTag.operand i in
 seek b 154 7=Some (a,0) /\ seek b 147 7=Some (c,0) /\
 seek b 128 1=Some (enables i,1) /\ seek b 127 1=Some (enables i,0) /\
 located 848 (886+35*i) a 7 /\ located 848 (890+35*i) c 7.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Definition routed st i z :=
 cut z 151 7=word st (CsrPathIqRs1.ren i) /\
 cut z 144 7=word st (StqFastTypeQBDTag.operand i) /\
 cut z 125 1=cut (word st (enables i)) 1 1 /\
 cut z 124 1=cut (word st (enables i)) 0 1.
Lemma wires d st i z : observed d st -> (i<8)%nat ->
 CsrPathIqSrc.same z (GprOpIqPacket.payload (contents st (GprOpIqTree.bus i))) -> routed st i z.
Proof.
 intros H I S. destruct (pins _ I) as (A&B&C&D&W&V).
 pose proof (GprOpIqTree.well_bus i I) as T. pose proof (proj1 (GprOpIqTree.wires _ I)) as Y.
 pose proof (S Tag1) as X1. pose proof (S Tag2) as X2. pose proof (S En1) as E1. pose proof (S En2) as E2.
 cbn [start width] in X1,X2,E1,E2.
 unfold routed. rewrite X1,X2,E1,E2,!GprOpIqPacket.high by lia.
 split;[exact (MatchExtract.full _ _ _ 154 7 _ H T ltac:(lia) ltac:(lia) ltac:(lia) A (proj1 (PhysicalPc.get _ _ H _ _ _ _ W)))|].
 split;[exact (MatchExtract.full _ _ _ 147 7 _ H T ltac:(lia) ltac:(lia) ltac:(lia) B (proj1 (PhysicalPc.get _ _ H _ _ _ _ V)))|].
 exact (conj (extract _ _ 128 1 _ _ T ltac:(lia) ltac:(lia) ltac:(lia) C)
   (extract _ _ 127 1 _ _ T ltac:(lia) ltac:(lia) ltac:(lia) D)).
Qed.
Theorem issued init env s t m j k :
 DutTrace.legal init env s j -> (m<8)%nat ->
 (forall q,(S t<=q<j)%nat -> flag (fst(s q)) PhysicalGuard.running=true) ->
 GprIqGrant.route s t m j k ->
 routed (fst(s(S t))) m (word (fst(s j)) k).
Proof.
 intros L I Run G. pose proof (GprIqGrant.select _ _ _ _ _ _ _ L G) as V.
 destruct (CsrPathIqSrc.traced _ _ _ _ _ _ _ L Run V) as (p&O&Y).
 destruct G as (x&b&l&B&_). pose proof (proj1 B) as N.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 rewrite (GprOpIqRoute.forwarded _ _ H _ _ I O) in Y. exact (wires _ _ _ _ H I Y).
Qed.
End CsrPathIqSrcRead.
