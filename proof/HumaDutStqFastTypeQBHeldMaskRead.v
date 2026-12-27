From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutEdge.
Import Bus LoadLogic.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutWbRobRetained.

From Huma Require Import HumaDutStqWrite HumaDutWbRobEnqueue.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutGprIqOneHot HumaDutGprIqLayout.
From Huma Require Import HumaDutCsrPathRowLaunch.
From Huma Require Import HumaDutCsrPathRowIssue HumaDutGprIqOneHot.
From Huma Require Import HumaDutStqFastTypeQBHeldArrival HumaDutStqFastTypeQBHeldDuo
 HumaDutStqFastTypeQBHeldSerial.

From Huma Require Import HumaDutStqFastTypeQBHeldIntTagStep.

From Huma Require Import HumaDutStqFastTypeQBHeldIntFlow HumaDutNpcDeepMaskBase
 HumaDutNpcDeepTagMarked HumaDutNpcDeepTagUnited HumaDutStqFastTypeQPlain HumaDutStqFastTypeQBUnited
 HumaDutStqFastTypeQBBirth.

From Huma Require Import HumaDutGprIqRead HumaDutStqFastTypeQBClear.
Module StqFastTypeQBHeldMaskRead.
Import CsrPathRowIssue CsrPathRowLaunch WbRobRetained StqFastTypeQBHeldIntFlow.
Theorem receive init env s k q n l b :
 DutTrace.legal init env s (S q) -> (0<k<q)%nat -> (n<128)%nat -> (l<6)%nat ->
 flag (fst(s k)) (emit l)=true -> tag (fst(s k)) l=Z.of_nat n ->
 fresh s k l -> unallocated s k q n ->
 StqFastTypeQPlain.no_atomic s (S q) -> StqFastTypeQBUnited.pending env s (S q) ->
 DutTrace.signal (env q) reset_n_id 1 1 -> flag (fst(s q)) 57664=true ->
 b=word (fst(s q)) 236989 -> forall x,NpcDeepMaskBase.younger (fst(s q)) n x ->
 Z.testbit (StqWrite.cut (word (fst(s k)) (GprIqLayout.arg l)) 38 32) b=true /\
 forall p,(k<=p<q)%nat -> StqFastTypeQBClear.cleared (fst(s p)) b=false.
Proof.
 intros M K N U E X Fr Un B P Reset G0 -> x Z0.
 destruct (NpcDeepTagUnited.maintained _ _ _ _ M B P) as [D [_ Grants]].
 pose proof (prefix _ _ _ _ k M ltac:(lia)) as L.
 pose proof (DutEdge.previous _ _ _ _ M) as Lq.
 destruct (StqFastTypeQBHeldDuo.identify init env s q k n l Lq ltac:(lia) N U E X Fr Un)
   as (t&m&A&Fit&i&Entry&Place).
 destruct (StqFastTypeQBHeldArrival.issued _ _ _ _ _ L (proj1 K) U E) as (a&v&[p [I0 _]]&F&A0&Y&R).
 pose proof (StqFastTypeQBHeldSerial.same_entry _ _ _ _ _ _ _ _ _ L U I0 Entry) as T0. subst a.
 destruct Entry as [[T [I Z]] [_ V]].
 destruct (Frame.at_edge _ _ _ _ (prefix _ _ _ _ (S t) L ltac:(lia))) as [d H].
 pose proof (WbRobEnqueue.same _ _ n v m H (conj A0 (eq_trans (eq_sym Y) X)) (proj2 A)) as Eq. subst v.
 destruct (Frame.at_edge _ _ _ _ L) as [e G].
 destruct (Frame.at_edge _ _ _ _ Lq) as [h O].
 pose proof (NpcDeepTagMarked.marked init env s q (S t) n m M D
   (Grants q ltac:(lia)) Reset ltac:(lia) (proj2 A) (proj2 (proj2 (proj1 A))) G0 x Z0) as Mark.
 destruct Mark as [Dep Clear].
 split;[|intros;apply Clear;lia].
 pose proof (proj1 (PhysicalPc.get h (fst(s q)) O 236989 5 849 1017 ltac:(vm_compute;auto))) as Bound.
 rewrite (GprIqRead.read _ _ _ _ G U (GprIqOneHot.selected _ _ _ _ G U I V)).
 destruct k as [|k];[lia|].
 change (StqFastTypeQBHeldIntTagStep.contains (GprIqLayout.held (fst(s(S k))) i) (word (fst(s q)) 236989)=true).
 rewrite (proj2 (StqFastTypeQBHeldIntTagStep.step _ _ _ _ _ _ L I Bound (proj1 (R k ltac:(lia))))).
 pose proof (prior init env s (S t) k m i (word (fst(s q)) 236989)
  (DutEdge.previous _ _ _ _ L) ltac:(lia) I Bound ltac:(intros;apply R;lia)
  ltac:(intros;apply Z;lia) (conj A0 F) Fit Place
  ltac:(split;[exact Dep|intros;apply Clear;lia])) as J.
 unfold StqFastTypeQBBirth.label in Clear. rewrite J,(Clear k ltac:(lia)). reflexivity.
Qed.
End StqFastTypeQBHeldMaskRead.
