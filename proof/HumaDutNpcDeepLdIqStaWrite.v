From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutStq.

From Huma Require Import HumaDutStqFastTypeAmoTree HumaDutStqFastTypeAmoBus.
Import StqFastTypeAmoTree.
Module B165 := StqFastTypeAmoBus.
From Huma Require Import HumaDutStqFastTypeAmoSlots HumaDutStqFastTypeAmoWrite
 HumaDutStqFastTypeAmoExpose HumaDutStqFastTypeAmoCompact.
From Huma Require Import HumaDutStqFastTypeQIssue HumaDutStqFastTypeQDecoded HumaDutStqFastTypeAmoCause HumaDutStqFastTypeAmoSlots HumaDutStqFastTypeQPlain HumaDutLdOwnerClass HumaDutStqFastTypeQOrigin.

From Huma Require Import HumaDutPc HumaDutEdge HumaDutStqFastTypeQBWidthGate HumaDutStqWrite
 HumaDutGprPermit HumaDutGprPermitFlow HumaDutMatchDiagTrace HumaDutStqFastTypeAmoCause.

Module NpcDeepLdIqStaWrite.
Import StqFastTypeAmoSlots StqFastTypeAmoCause StqFastTypeQBWidthGate.
Definition raw i:=nth i [L 276580 67 448;L 276515 67 468;L 276451 67 488;L 276391 67 508;L 276330 67 528;L 276268 67 548;L 276221 67 568;L 276163 67 586] (L 0 0 0).
Definition sc i:=nth i [L 219861 17 344;L 219901 18 34;L 219942 18 142;L 219983 19 43;L 220024 19 151;L 220065 20 58;L 220105 20 166;L 220146 21 71] (L 0 0 0).
Lemma pins i : (i<8)%nat -> let a:=GprPermitFlow.ren i in
 located 848 (862+35*i)%nat a 1 /\ atwidth (sc i) 1 /\
 drives (raw i) 1 (VExprCond (node (Stq.id (StqFastTypeQIssue.amo i))) (op (sc i)) (node a)) /\
 whole (compact i) 129 (id (raw i))=true.
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split|]);lia. Qed.
Lemma clear init env s j i : DutTrace.legal init env s (S j) -> (i<8)%nat ->
 let st:=fst(s(S j)) in StqFastTypeQOrigin.kind st i=6 ->
 word st (id (raw i))=0.
Proof.
 intros L I st K. destruct (pins _ I) as (A&B&C&_).
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 pose proof (tap_bit _ _ H _ _ _ A) as X.
 pose proof (tap_bit _ _ H _ _ _ B) as Y.
 pose proof (LdOwnerClass.eq5 d st H _ _ 18 (proj1 (StqFastTypeQDecoded.checked i I)) ltac:(lia)
    (proj1 (StqFastTypeQIssue.checked _ I))) as U.
 rewrite <- (proj1 (StqFastTypeQDecoded.links st _ I)),K in U.
 assert (N:GprPermitFlow.rb st i=0).
 { unfold st. rewrite (GprPermitFlow.latchR _ _ _ _ _ L I).
   apply (GprPermit.sent _ _ _ _ _ (DutEdge.previous _ _ _ _ L) I). left.
   exact (StqFastTypeQIssue.opcode _ _ _ _ _ L I K). }
 change (StqWrite.cut (word st (GprPermitFlow.ren i)) 0 1=0) in N.
 rewrite StqWrite.cut_zero,(Z.mod_small _ _ (proj1 (PhysicalPc.get _ _ H _ _ _ _ A))) in N by lia.
 assert (G:rd d st (id (raw i))=value 1 0).
 { apply (compute _ _ H _ _ _ _ _ _ C).
   unfold ev,op,RV.resize,RV.cast,node. cbn [evalExpr].
   unfold PhysicalGuard.read in U,X,Y. rewrite U,X,Y. unfold flag. rewrite N.
   destruct (word st (id (sc i))=?1);reflexivity. }
 exact (Stq.result _ _ H (Stq.Pin (id (raw i)) (ReadZero.page (raw i)) (idx (raw i))) _ _ _ C G).
Qed.
Section Net.
Variables d st:State.
Hypothesis H:observed d st.
Lemma shifted_input i : (i<4)%nat -> exists t,B165.field (fresh i) 123 42=Some (Some t) /\ offset t=Some 126 /\ key t=source i.
Proof. do 4 (destruct i;[intro;eexists;split;[reflexivity|split;reflexivity]|]);lia. Qed.
Lemma high k n : (k<4)%nat -> 123<=n<165 ->
 data st (fresh k) n <-> hit st (StqFastTypeAmoCompact.ports k) (3+n).
Proof.
 intros K N. destruct (shifted_input _ K) as [t [Y [O A]]].
 pose proof (B165.slice d st _ 123 42 _ H (proj1 (proj1 (input_port _ K))) ltac:(lia) ltac:(lia) ltac:(rewrite (proj2 (proj1 (input_port _ K)));lia) Y) as C.
 unfold B165.read,pick,StqWrite.cut in C. rewrite O,A in C.
 pose proof (f_equal (fun z=>Z.testbit z (n-123)) C) as Z. cbv beta in Z.
 rewrite !MatchDiagTrace.slice_bits,(proj2 (Z.ltb_ge (n-123) 0) ltac:(lia)),(proj2 (Z.leb_gt 42 (n-123)) ltac:(lia)) in Z by lia.
 cbn [orb] in Z. unfold data,hit. rewrite (root_at _ K).
 replace (n-123+123) with n in Z by lia. replace (n-123+126) with (3+n) in Z by lia. rewrite Z;reflexivity.
Qed.
Lemma upper i n : (i<64)%nat -> 123<=n<165 ->
 hit st (StqFastTypeAmoWrite.ports i) n <->
 exists k,(k<8)%nat /\ dispatched st i k /\ data st (compact k) (3+n).
Proof.
 intros I N. rewrite (write _ _ H i n I ltac:(lia)). split.
 - intros (m&M&A&B). rewrite (high _ _ M N),(compress _ _ H m (3+n) M ltac:(lia)) in B.
   destruct B as (k&K&Y&Z). exists k. split;[exact K|]. split;[exists m;tauto|exact Z].
 - intros (k&K&[m [M [A B]]]&Z). exists m. split;[exact M|]. split;[exact A|].
   rewrite (high _ _ M N),(compress _ _ H m (3+n) M ltac:(lia)). exists k;tauto.
Qed.

End Net.
Lemma writing init env s j i :
 DutTrace.legal init env s (S j) -> (i<64)%nat -> StqFastTypeQPlain.no_atomic s (S(S j)) ->
 let st:=fst(s(S j)) in hit st (StqFastTypeAmoWrite.ports i) 126 -> False.
Proof.
 intros L I A st W. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (proj1 (upper d st H i 126 I ltac:(lia)) W) as (m&M&D&V).
 destruct (StqFastTypeQIssue.issue d st _ _ H M D) as (B&F&K&_).
 destruct K as [K|K];[|exact (A (S j) m ltac:(lia) B F K)].
 pose proof (StqFastTypeAmoExpose.one d st H _ 129 _ (proj1 (proj1 (lane _ M))) ltac:(rewrite (proj2 (proj1 (lane _ M)));lia)
    (proj2 (proj2 (proj2 (pins _ M)))) V) as Z. unfold st in Z. rewrite (clear _ _ _ _ _ L M K) in Z. discriminate.
Qed.
End NpcDeepLdIqStaWrite.
