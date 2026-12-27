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

From Huma Require Import HumaDutStqFastTypeQBStdTree HumaDutStqFastTypeQBStdBus.
Import StqFastTypeQBStdTree.
Module B165 := StqFastTypeQBStdBus.
From Huma Require Import HumaDutStqFastTypeQBStdSlots HumaDutStqFastTypeQBStdWrite
 HumaDutStqFastTypeQBStdExpose HumaDutStqFastTypeQBStdCompact.
From Huma Require Import HumaDutStqFastTypeQBStdDispatch HumaDutStqFastTypeQIssue HumaDutStqFastTypeQDecoded HumaDutStqFastTypeAmoCause HumaDutStqFastTypeAmoSlots HumaDutStqFastTypeQPlain HumaDutLdOwnerClass HumaDutStqFastTypeQOrigin.
Module StqFastTypeQBStdCause.
Import StqFastTypeQBStdSlots.
Definition raw i:=nth i [(ReadZero.L 276579 17 333);(ReadZero.L 276514 18 23);(ReadZero.L 276450 18 131);(ReadZero.L 276390 19 32);(ReadZero.L 276329 19 140);(ReadZero.L 276267 20 47);(ReadZero.L 276220 20 155);(ReadZero.L 276162 21 60)] (ReadZero.L 0 0 0).
Definition high i:=nth i [(ReadZero.L 235515 848 874);(ReadZero.L 235550 848 909);(ReadZero.L 235585 848 944);(ReadZero.L 235620 848 979);(ReadZero.L 235655 848 1014);(ReadZero.L 235690 848 1049);(ReadZero.L 235725 848 1084);(ReadZero.L 235760 848 1119)] (ReadZero.L 0 0 0).
Definition low i:=nth i [(ReadZero.L 235503 848 862);(ReadZero.L 235538 848 897);(ReadZero.L 235573 848 932);(ReadZero.L 235608 848 967);(ReadZero.L 235643 848 1002);(ReadZero.L 235678 848 1037);(ReadZero.L 235713 848 1072);(ReadZero.L 235748 848 1107)] (ReadZero.L 0 0 0).

Lemma links i : (i<8)%nat ->
 id (raw i)=line i /\ id (high i)=StqFastTypeAmoSlots.line i /\
 atwidth (high i) 1 /\ atwidth (low i) 1 /\
 drives (raw i) 2 (VExprCond (node (Stq.id (StqFastTypeQIssue.amo i))) (RV.lit 2 2)
  (join 2 1 (op (high i)) (op (low i)))).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat constructor|]);lia. Qed.
Lemma extract start env s j i : DutTrace.legal start env s (S j) -> (i<8)%nat ->
 let st:=fst (s (S j)) in StqFastTypeQOrigin.kind st i=6 ->
 Z.testbit (word st (line i)) 1=false.
Proof.
 intros L I st K. destruct (links _ I) as (E&F&A&B&C).
 destruct (Frame.at_edge _ _ _ _ L) as [d H]. fold st in H.
 pose proof (StqFastTypeQIssue.opcode _ _ _ _ _ L I K) as Code.
 pose proof (tap_bit _ _ H _ _ _ A) as X.
 assert (N:flag st (id (high i))=false).
 { destruct (flag _ _) eqn:V;[|reflexivity]. unfold flag in V. apply Z.eqb_eq in V.
   rewrite F in V. pose proof (StqFastTypeAmoCause.sent _ _ _ _ _ L I V). congruence. }
 rewrite N in X. pose proof (tap_bit _ _ H _ _ _ B) as Y.
 pose proof (LdOwnerClass.eq5 d st H _ _ 18 (proj1 (StqFastTypeQDecoded.checked i I)) ltac:(lia)
    (proj1 (StqFastTypeQIssue.checked _ I))) as U.
 rewrite <- (proj1 (StqFastTypeQDecoded.links st _ I)),K in U.
 assert (G:rd d st (id (raw i))=value 2 (Z.b2z (flag st (id (low i))))).
 { apply (compute _ _ H _ _ _ _ _ _ C).
   unfold ev,op,join,RV.resize,RV.cast,node. cbn [evalExpr].
   unfold PhysicalGuard.read in U,X,Y. rewrite U,X,Y. destruct (flag st (id (low i)));reflexivity. }
 pose proof (Stq.result _ _ H (Stq.Pin (id (raw i)) (ReadZero.page (raw i)) (idx (raw i))) _ _ _ C G) as L1. cbn [Stq.id] in L1. rewrite <- E,L1. destruct (flag st (id (low i)));reflexivity.
Qed.
Definition dispatched st i k :=
 exists p, (p<4)%nat /\ route st (StqFastTypeQBStdWrite.ports i) p /\
   route st (StqFastTypeQBStdCompact.ports p) k.
Lemma root_at i : (i<4)%nat -> id (root (StqFastTypeQBStdCompact.ports i))=source i.
Proof. do 4 (destruct i;[reflexivity|]);lia. Qed.

Lemma writing start env s j i :
 DutTrace.legal start env s (S j) -> (i<16)%nat -> StqFastTypeQPlain.no_atomic s (S (S j)) ->
 let st:=fst (s (S j)) in hit st (StqFastTypeQBStdWrite.ports i) 127 -> False.
Proof.
 intros L I N st W. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (StqFastTypeQBStdWrite.turn d st _ H I W) as [p [P [X B]]].
 pose proof (StqFastTypeQBStdExpose.new d st H _ P B) as R.
 rewrite <- (root_at _ P) in R.
 destruct (StqFastTypeQBStdCompact.turn d st _ H P R) as [k [K [Y V]]].
 destruct (StqFastTypeQBStdDispatch.dispatch d st H p k P K Y) as [A [S0 D]].
 pose proof (N (S j) k ltac:(lia) A D) as E.
 destruct (proj1 (StqFastTypeQIssue.classify _ _ _ H K S0)) as [T|T];[|exact (E T)].
 pose proof (StqFastTypeQBStdExpose.packet d st H _ K V) as Z.
 unfold st in Z. rewrite (extract _ _ _ _ _ L K T) in Z. discriminate.
Qed.
End StqFastTypeQBStdCause.
