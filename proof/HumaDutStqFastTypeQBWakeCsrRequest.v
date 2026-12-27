From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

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

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutLoadCore HumaDutReadRoute HumaDutCsrIrq.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutBus.
Import Bus.
From Huma Require Import HumaDutStore.
Import NativeStore.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutSelect.

From Huma Require Import HumaDutNpcDeepLdIqWakePins HumaDutGprOpIqRoute.
From Huma Require Import HumaDutStqFastTypeQBWakeCsrFma HumaDutMatchExtract HumaDutMatchTree
 HumaDutPc HumaDutTrace HumaDutGprOpIqTree HumaDutGprOpIqRoute HumaDutNpcDeepLdIqWakeAsk.
Module StqFastTypeQBWakeCsrRequest.
Import NpcDeepLdIqWakePins MatchTree MatchExtract.
Definition request l:=nth l [pt 17135 744 894;pt 17147 744 897;pt 17160 744 964;pt 17172 744 967;pt 17186 744 970;pt 17198 744 973;pt 17211 744 976] (pt 0 0 0).
Definition test l:=nth l [pt 17132 651 682;pt 17144 657 7;pt 17157 662 10;pt 17169 667 12;pt 17182 672 14;pt 17195 678 5;pt 17208 678 11] (pt 0 0 0).
Definition inv l:=nth l [pt 17134 743 814;pt 17146 743 817;pt 17159 743 884;pt 17171 743 887;pt 17185 743 890;pt 17197 743 893;pt 17210 743 896] (pt 0 0 0).
Definition src:=NpcDeepLdIqWakeAsk.src false.
Definition slice:=NpcDeepLdIqWakeAsk.slice false.
Lemma pins l:(l<7)%nat ->
 atwidth (src l) 168 /\ atwidth (inv l) 1 /\
 drives (test l) 1 (la (slice l 126 1) (slice l 123 1)) /\
 drives (request l) 1 (la (op (test l)) (op (inv l))).
Proof. intro I. do 7 (destruct l;[vm_compute;repeat constructor;discriminate|]);lia. Qed.
Lemma input_bit d st l : observed d st -> (l<7)%nat ->
 Z.testbit (word st (id (src l))) 126=false -> flag st (id (request l))=false.
Proof.
 intros H L0 N. destruct (pins l L0) as (A&D&B&E).
 set (z:=word st (id (src l))) in *.
 assert (G:forall i n,0<=i -> 0<n -> i+n<=168 ->
   Select.good d st n (slice l i n) (StqWrite.cut z i n)).
 { intros i n I W Q. apply (good_tap _ _ H n (ReadZero.t (src l) 168 i) W).
   split;[exact A|]. change (0<=i /\ i+n<=168 /\ 168<2^32);lia. }
 assert (R:forall i,0<=i<168 -> ev d st (slice l i 1)=value 1 (Z.b2z (Z.testbit z i))).
 { intros i I. destruct (G i 1 ltac:(lia) ltac:(lia) ltac:(lia)) as [X Y].
   rewrite Y,<-Reclaim.extract by lia. unfold StqWrite.cut in X |- *.
   destruct (ReadZero.bool1 _ X) as [q V]. rewrite V. destruct q;reflexivity. }
 pose proof (ReadZero.logical _ _ H _ _ _ _ _ B (R 126 ltac:(lia)) (R 123 ltac:(lia))) as Z0.
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ E Z0 (tap_bit _ _ H _ _ _ D)) as U.
 rewrite (ReadRoute.bit_value _ _ _ _ U),N. reflexivity.
Qed.
Lemma clear init env s p m l : DutTrace.legal init env s (S p) -> (m<8)%nat ->
 GprOpIqRoute.owns (fst(s(S p))) m l -> flag (fst(s(S p))) (id (request l))=false.
Proof.
 intros L M R. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 apply (input_bit _ _ _ H (proj1 R)).
 unfold src. rewrite (NpcDeepLdIqWakeAsk.port false l (proj1 R)),(GprOpIqRoute.forwarded _ _ H _ _ M R).
 pose proof (StqFastTypeQBWakeCsrFma.clear _ _ _ _ _ L M) as X.
 set (k:=StqFastTypeQBWakeCsrFma.ren StqFastTypeQBWakeCsrFma.C m) in *.
 assert (B:seek (GprOpIqTree.bus m) 126 1=Some (k,0)) by (unfold k;do 8 (destruct m;[reflexivity|]);lia).
 assert (V:located 848 (891+35*m) k 1) by (unfold k;do 8 (destruct m;[vm_compute;auto|]);lia).
 rewrite <-Reclaim.extract by lia. change ((cut (contents (fst(s(S p))) (GprOpIqTree.bus m)) 126 1=?1)=false).
 rewrite (MatchExtract.full d _ _ 126 1 _ H (GprOpIqTree.well_bus _ M) ltac:(lia) ltac:(lia)
   ltac:(rewrite (proj1 (GprOpIqTree.wires _ M));lia) B (proj1 (PhysicalPc.get _ _ H _ _ _ _ V))). exact X.
Qed.
End StqFastTypeQBWakeCsrRequest.
