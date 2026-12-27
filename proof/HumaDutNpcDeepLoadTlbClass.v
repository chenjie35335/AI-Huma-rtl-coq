From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.

Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge.

From Huma Require Import HumaDutStqWrite HumaDutEdge HumaDutLdOwnerPins HumaDutLdOwnerUpdate
 HumaDutExLoadAgPins HumaDutExLoadAgUpdate HumaDutExLoadArray.
Import StqWrite LdOwnerPins LdOwnerUpdate ExLoadAgPins ExLoadAgUpdate.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.

From Huma Require Import HumaDutPipelineLoadPaSelect HumaDutExLoadAgHistory.
From Huma Require Import HumaDutPipelineLoadPaStep HumaDutLdOwnerHistory.
From Huma Require Import HumaDutPipelineLoadPaHistory HumaDutNpcDeepLoadTlbBlocked
 HumaDutNpcDeepLdIqLsuBack HumaDutNpcDeepLdIqGuard HumaDutNpcDeepLdIqLifetime
 HumaDutNpcDeepLdIqUnique HumaDutNpcDeepLdArrival HumaDutWbRobRetained
 HumaDutNpcDeepLdIqLsuTlMux HumaDutExLoadMux HumaDutStqFastTypeQPlain HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepStaTlbLdLive HumaDutNpcDeepStaTlbLdGate HumaDutNpcDeepStaTlbLdArray HumaDutNpcDeepStaTlbPins HumaDutBus
 HumaDutNpcDeepLdDistinct HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState HumaDutNpcDeepLdKeep HumaDutNpcDeepLdIssue HumaDutCsrPathIqLoadPending
 HumaDutNpcDeepTagUnited HumaDutFrontRetired HumaDutWbRobNonzero HumaDutWbRobEnqueue HumaDutLdOwnerShift HumaDutFrame HumaDutWbRobEdge.
From Huma Require Import HumaDutStqFastTypeQRing HumaDutStqFastTypeQREdge HumaDutStqFastTypeQOrigin HumaDutRobDoneHistory
 HumaDutRobDoneEnqueue HumaDutRobDoneBase HumaDutLdOwnerOrigin HumaDutLdOwnerUnique HumaDutLdOwnerMatrixRead HumaDutWbRobEnqueue.
Module NpcDeepLoadTlbClass.
Import WbRobRetained LdOwnerHistory.
Definition kind st n := exists m,WbRobEnqueue.targets st n m /\
 (StqFastTypeQOrigin.kind st m=5 \/ StqFastTypeQOrigin.kind st m=18).
Lemma owned init env s k q h n:
 DutTrace.legal init env s k -> 0<=q<64 -> latest s k q=Some h ->
 LdOwnerRead.index (fst(s k)) q=Z.of_nat n -> kind (fst(s h)) n.
Proof.
 intros L Q W X. pose proof (proj1 (proj1 (most_recent _ _ _ _) W)) as T.
 destruct (LdOwnerOrigin.recent _ _ _ _ _ _ L Q W) as (i&I&N&_&Y).
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ h L ltac:(lia))) as [d H].
 destruct (LdOwnerUnique.unique _ _ H _ I N) as [p S0].
 destruct (LdOwnerUnique.selected_id _ _ H _ _ I ltac:(rewrite S0;now left)) as [A [B J]].
 unfold LdOwnerMatrixRead.vector in Y. rewrite S0 in Y. cbn [map fold_right] in Y. rewrite Z.lor_0_r,J in Y.
 exists (LdOwnerShift.ordinal p). split.
 - exact (conj A (eq_trans (f_equal fst (eq_sym Y)) X)).
 - assert (D:forall m,(m<8)%nat -> LdOwnerOrigin.kind_at (fst(s h)) m=StqFastTypeQOrigin.kind (fst(s h)) m).
   { intros m M. do 8 (destruct m;[reflexivity|]);lia. }
   rewrite <-D by exact (proj1 A). exact B.
Qed.
Import StqFastTypeQRing.
Lemma held init env s j h n:
 DutTrace.legal init env s j -> RobHistory.continuous env s h j n ->
 kind (fst(s h)) n -> forall t,(h<t<=j)%nat -> row (fst(s t)) n<>6.
Proof.
 intros L [T [C U]] [m [[A X] K]].
 pose proof (WbRobRetained.prefix _ _ _ _ (S h) L ltac:(lia)) as P.
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ P)) as [d H].
 pose proof (proj1 (proj2 (proj2 (C h ltac:(lia))))) as Bound.
 destruct (C h ltac:(lia)) as [R [G _]].
 pose proof (proj2 (StqFastTypeQREdge.step _ _ _ _ P R G) m A) as W.
 destruct (RobEnqueue.position _ _ H m A) as [J Z0]. unfold RobEnqueue.target in Z0.
 unfold idx in W. rewrite <-Z0,X,Nat2Z.id in W.
 induction t as [|t IH];intro V;[lia|].
 destruct (Nat.eq_dec t h) as [->|D];[lia|].
 rewrite (StqFastTypeQREdge.next _ _ _ _ _ (WbRobRetained.prefix _ _ _ _ (S t) L ltac:(lia)) (proj1 (C t ltac:(lia))) Bound),
  (U t ltac:(lia)). apply IH;lia.
Qed.
End NpcDeepLoadTlbClass.
