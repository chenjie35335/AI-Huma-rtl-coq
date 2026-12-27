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

From Huma Require Import HumaDutStqWrite.

From Huma Require Import HumaDutMatchPath HumaDutStq.

Import Stq StqWrite.
From Huma Require Import HumaDutStqFastTypeQOrigin.
From Huma Require Import HumaDutStqFastTypeQDecoded.

From Huma Require Import HumaDutLdOwnerClass.

From Huma Require Import HumaDutMatchPath.

From Huma Require Import HumaDutStqDataSelect HumaDutStqDataIssue HumaDutStqDataSelect
 HumaDutStqDataIssue.

From Huma Require Import HumaDutStqFastTypeQBStdSlots.

From Huma Require Import HumaDutStqFastTypeQBDHistory HumaDutStqFastTypeQBDRow
 HumaDutStqFastTypeQBStdSlots HumaDutStqFastTypeQBStdBus HumaDutStqFastTypeQOrigin.

From Huma Require Import HumaDutStqDataIssue HumaDutStqDataSelect HumaDutStqDataPrf.
From Huma Require Import HumaDutStqFastTypeQBDTags HumaDutStqFastTypeQBStdBus
 HumaDutStqFastTypeQBStdSlots.

From Huma Require Import HumaDutStqFastTypeQDecoded HumaDutLdOwnerClass HumaDutStqDataSelect
 HumaDutStqDataPrf HumaDutStqFastTypeQBStdSlots HumaDutStqFastTypeQBStdBus.
Module StqFastTypeQBDTag.

Import StqFastTypeQBDHistory StqFastTypeQBDRow StqFastTypeQBStdSlots.
Module B:=StqFastTypeQBStdBus.
Definition operand i:=235531+35*Z.of_nat i.
Definition tag (s:nat->IFF) a i:=word (fst(s a)) (operand i).
Definition ctrl l:=nth l [(ReadZero.L 276578 17 339);(ReadZero.L 276513 18 29);(ReadZero.L 276449 18 137);(ReadZero.L 276389 19 38);(ReadZero.L 276328 19 146);(ReadZero.L 276266 20 53);(ReadZero.L 276218 20 161);(ReadZero.L 276161 21 66)] (ReadZero.L 0 0 0).
Definition six l:=nth l [(ReadZero.L 223089 2 414);(ReadZero.L 223110 2 629);(ReadZero.L 223131 2 850);(ReadZero.L 223153 2 1077);(ReadZero.L 223173 2 1310);(ReadZero.L 223192 3 149);(ReadZero.L 223213 3 394);(ReadZero.L 223233 3 642)] (ReadZero.L 0 0 0).
Definition high l:=nth l [(ReadZero.L 235524 848 883);(ReadZero.L 235559 848 918);(ReadZero.L 235594 848 953);(ReadZero.L 235629 848 988);(ReadZero.L 235664 848 1023);(ReadZero.L 235699 848 1058);(ReadZero.L 235734 848 1093);(ReadZero.L 235769 848 1128)] (ReadZero.L 0 0 0).
Definition low l:=nth l [(ReadZero.L 235528 848 887);(ReadZero.L 235563 848 922);(ReadZero.L 235598 848 957);(ReadZero.L 235633 848 992);(ReadZero.L 235668 848 1027);(ReadZero.L 235703 848 1062);(ReadZero.L 235738 848 1097);(ReadZero.L 235773 848 1132)] (ReadZero.L 0 0 0).
Lemma pins i : (i<8)%nat ->
 atwidth (high i) 1 /\ atwidth (low i) 1 /\
 ReadZero.drives (six i) 1 (VExprBinOp VBinEq (Stq.ref (StqFastTypeQDecoded.kindpin i)) (RV.lit 5 6)) /\
 ReadZero.drives (ctrl i) 2 (VExprCond (ReadZero.op (six i)) (RV.lit 2 1)
  (join 2 1 (ReadZero.op (high i)) (ReadZero.op (low i)))).
Proof. do 8 (destruct i;[intro;vm_compute;repeat split|]);lia. Qed.
Lemma fields i : (i<8)%nat ->
 (exists t,B.field (compact i) 147 7=Some (Some t) /\ offset t=None /\ key t=operand i) /\
 (exists t,B.field (compact i) 127 1=Some (Some t) /\ offset t=Some 0 /\ key t=ReadZero.id (ctrl i)).
Proof. do 8 (destruct i;[intro;split;(eexists;split;[reflexivity|split;reflexivity])|]);lia. Qed.
Local Opaque compact.
Lemma used d st i :
 observed d st -> (i<8)%nat -> StqFastTypeQOrigin.kind st i=6 ->
 StqWrite.cut (B.val st (compact i)) 127 1=1.
Proof.
 intros H I K. destruct (pins _ I) as (A1&A2&Y&Z).
 pose proof (tap_bit _ _ H _ _ _ A1) as X1. pose proof (tap_bit _ _ H _ _ _ A2) as X2.
 pose proof (LdOwnerClass.eq5 d st H (Stq.Pin (ReadZero.id (six i)) (ReadZero.page (six i)) (ReadZero.idx (six i))) _ 6 (proj1 (StqFastTypeQDecoded.checked _ I)) ltac:(lia) Y) as U.
 rewrite <- (proj1 (StqFastTypeQDecoded.links st _ I)),K in U.
 assert (A:rd d st (ReadZero.id (ctrl i))=value 2 1).
 { apply (compute _ _ H _ _ _ _ _ _ Z).
   unfold ev,join,ReadZero.op,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in U,X1,X2. cbn [Stq.id] in U. rewrite U,X1,X2. destruct (flag st (ReadZero.id (high i))),(flag st (ReadZero.id (low i)));reflexivity. }
 destruct (proj2 (fields _ I)) as (t&W&O&E).
 destruct (proj1 (lane _ I)) as [V F].
 rewrite (B.slice d st _ 127 1 _ H V ltac:(lia) ltac:(lia) ltac:(lia) W).
 unfold B.read,pick. rewrite O,E.
 pose proof (Stq.result _ _ H (Stq.Pin (ReadZero.id (ctrl i)) (ReadZero.page (ctrl i)) (ReadZero.idx (ctrl i))) _ _ _ Z A) as R. cbn [Stq.id] in R. rewrite R.
 reflexivity.
Qed.
Theorem origin start env s m p t k :
 DutTrace.legal start env s m -> StqDataIssue.supported p -> routed env s m p t k ->
 StqFastTypeQOrigin.kind (fst(s(S t))) k=6 ->
 let st:=fst(s m) in
 StqDataPrf.tagno st (StqDataSelect.rf p)=tag s (S t) k /\
 StqDataSelect.omit st p=(tag s (S t) k=?0).
Proof.
 intros L P X K st. pose proof X as [i [_ [_ [[U _] [I _]]]]].
 destruct (Frame.at_edge _ _ _ _ (MatchPath.earlier _ _ _ _ (S t) L ltac:(lia))) as [d H].
 pose proof (StqFastTypeQBDTags.field _ _ _ _ _ _ _ Operand L P X) as A.
 pose proof (StqFastTypeQBDTags.field _ _ _ _ _ _ _ Used L P X) as D.
 change (StqDataPrf.tagno st (StqDataSelect.rf p)=StqWrite.cut (B.val (fst(s(S t))) (compact k)) 147 7) in A.
 change (pick st 1 (StqDataSelect.used_tap p)=StqWrite.cut (B.val (fst(s(S t))) (compact k)) 127 1) in D.
 rewrite (used _ _ _ H I K) in D.
 destruct (proj1 (fields _ I)) as (v&W&O&E).
 destruct (proj1 (lane _ I)) as [V F].
 rewrite (B.slice _ _ _ 147 7 _ H V ltac:(lia) ltac:(lia) ltac:(lia) W) in A.
 unfold B.read,pick in A. rewrite O,E in A.
 split;[exact A|]. unfold StqDataSelect.omit. rewrite D,A. reflexivity.
Qed.
End StqFastTypeQBDTag.
