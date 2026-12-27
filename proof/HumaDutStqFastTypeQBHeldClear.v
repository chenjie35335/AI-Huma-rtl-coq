From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutReclaim.

From Huma Require Import HumaDutGprIqLayout.
From Huma Require Import HumaDutCsrPathRowLaunch.

From Huma Require Import HumaDutCsrPathRowFf HumaDutReadRoute HumaDutResult HumaDutResultCheck
 HumaDutStqFastTypeQBHeldTaken.
Module StqFastTypeQBHeldClear.
Import ReadZero.
Import StqFastTypeQBHeldTaken.
Definition clear i := t (union 5) 64 (Z.of_nat i).
Local Definition port l:=Result.P (id l) (ReadZero.page l) (idx l).
Local Definition pages:=Eval vm_compute in List.app (List.repeat false 519) [true].
Local Definition test f i:=ResultCheck.drives_b f (port (CsrPathRowFf.keep (CsrPathRowFf.state i))) 1 (VExprUniOp VUniNot (tap_expr 1 (clear i))).
Local Lemma all_rows:(let f:=ResultCheck.cache pages in forallb (test f) (seq 0 64))=true.
Proof. vm_compute;reflexivity. Qed.
Lemma ports i : (i<64)%nat ->
 drives (CsrPathRowFf.keep (CsrPathRowFf.state i)) 1 (VExprUniOp VUniNot (tap_expr 1 (clear i))).
Proof.
 intro I. pose proof all_rows as H. cbv zeta in H.
 exact (ResultCheck.drives_ok pages (port (CsrPathRowFf.keep (CsrPathRowFf.state i))) 1 _
   (proj1 (forallb_forall _ _) H i (proj2 (in_seq 64 0 i) ltac:(lia)))).
Qed.
Lemma clear_set d st l i :
 observed d st -> (l<6)%nat -> (i<64)%nat -> flag st (CsrPathRowLaunch.emit l)=true ->
 pick st 1 (GprIqLayout.take l i)=1 -> flag st (id (CsrPathRowFf.keep (CsrPathRowFf.state i)))=false.
Proof.
 intros H J I E T. pose proof (accum d st H l 5 _ ltac:(lia) (qualified _ _ H _ _ J I E T)) as A.
 rewrite <- Reclaim.extract in A by lia. apply Z.eqb_eq in A.
 change (pick st 1 (clear i)=1) in A.
 assert (P:proper 1 (clear i)).
 { unfold proper,clear,t. split;[vm_compute;auto|]. cbn [offset size]. lia. }
 destruct (good_tap d st H 1 _ ltac:(lia) P) as [_ X]. rewrite A in X.
 assert (C:PhysicalGuard.read d st (id (CsrPathRowFf.keep (CsrPathRowFf.state i))) false).
 { apply (compute _ _ H _ _ _ _ _ _ (ports _ I)). unfold ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in X. rewrite X. reflexivity. }
 exact (ReadRoute.bit_value _ _ _ _ C).
Qed.
End StqFastTypeQBHeldClear.
