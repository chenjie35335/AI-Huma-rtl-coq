From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutStq HumaDutRobFlags
  HumaDutReclaim HumaDutReadRoute.
From Huma Require Import HumaDutPtwNext HumaDutEdge HumaDutEdgeRetire HumaDutReadZero
  HumaDutPc HumaDutRetire.
From Huma Require HumaWalkChecker.
Import ReadZero LoadLogic PtwNext.
From Huma Require Import HumaDutReadRoute HumaDutArbBus HumaDutReadTree.
From Huma Require Import HumaDutPtwNextThreshold HumaDutPtwNextAddress HumaDutMatchFtqLogic.
From Huma Require Import HumaDutPtwNextSelect.
From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutPtwNextPacked HumaDutPtwNextSelectCheck
  HumaDutWalkNextBarePhase HumaDutWalkNextBareIdle HumaDutPtwNextLookupRecords.
From Huma Require Import HumaDutPtwNextPpn HumaDutPtwNextResult HumaDutPtwNextPayload
  HumaDutPtwNextAligned HumaDutPtwNextObserved HumaDutPtwNextKeep HumaDutPtwNextValid
  HumaDutPtwNextPage HumaDutPtwNextDirect.
From Huma Require HumaWalkChecker.
From Huma Require Import HumaDutCsrIrq HumaDutPtwNextTranslated.
From Huma Require Import HumaDutPtwNextCanonical HumaDutSelect HumaDutPtwNextReady.
Module PipelineFetchSlow.
Section Local.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation B:=(PhysicalGuard.read d st).
Local Notation F:=(flag st).
Lemma raw: F 330094=false -> good d st 2 (node 330093) 0.
Proof.
 intro N.
 set (t:=Tap 330097 60 (Some 58) 119 290).
 pose proof (RobFlags.bit_at _ _ H t ltac:(unfold t;vm_compute;repeat constructor;discriminate)) as A.
 pose proof (tap_bit _ _ H 160023 124 355 ltac:(vm_compute;auto)) as X.
 pose proof (tap_bit _ _ H 159374 119 291 ltac:(vm_compute;auto)) as Y.
 assert (Z0:good d st 2 (RV.lit 2 0) 0) by (split;[cbn;lia|reflexivity]).
 assert (Gate: F 160023=false -> (pick st 1 t=?1)=true -> F 159374=false).
 { intros G T. rewrite G in X. rewrite T in A.
  pose proof (ReadTree.select_bit _ _ H 330056 122 279 159374 (RV.lit 1 1) (RV.lit 1 0)
    _ true false ltac:(vm_compute;reflexivity) (tap_bit _ _ H 159374 119 291 ltac:(vm_compute;auto))
    ltac:(split;[cbn;lia|reflexivity]) ltac:(split;[cbn;lia|reflexivity])) as M.

   pose proof (mux_value _ _ H 330057 1 124 357 (tap_expr 1 t) 330056 381719
     (Z.b2z (if F 159374 then true else false)) ltac:(unfold t;vm_compute;reflexivity)
     ltac:(lia) ltac:(destruct (F 159374);cbn;lia) A M (U 381719 8%nat 1123%nat ltac:(vm_compute;reflexivity))) as J.
   pose proof (PtwNext.pass _ _ H U 330058 129 885 160023 381720 330057 8 1124 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) X J) as K.
   assert (V:B 330085 (if F 159374 then true else false)).
   { apply (compute _ _ H 330085 1 131 190 (VExprCond (tap_expr 1 t) (node 330058) (RV.lit 1 0)) _ ltac:(unfold t;vm_compute;reflexivity)).
     unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold ev in A. unfold PhysicalGuard.read in K.
     rewrite A,K. destruct (F 159374);reflexivity. }
   pose proof (PtwNext.pass _ _ H U 330086 133 603 160023 381737 330085 8 1141 _
    ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) X V) as Q.
   pose proof (ReadTree.select_bit _ _ H 330094 156 333 160023 (RV.lit 1 0) (node 330086)
     false false _ ltac:(vm_compute;reflexivity) X ltac:(split;[cbn;lia|reflexivity]) (ReadTree.good_bit _ _ _ _ Q)) as D.
   rewrite (ReadRoute.bit_value _ _ _ _ D) in N. destruct (F 159374);[discriminate|reflexivity]. }
 assert (G: F 160023=false -> good d st 2 (node 330084) 0).
 { intro O. rewrite O in X.
   apply (PtwAddress.inactive d st H U 330084 196 45 160023 381736 330083 1140 2 _
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) X).
   assert (D:good d st 2 (node 330055) (word st 330055)) by exact (PhysicalPc.get _ _ H 330055 2 191 111 ltac:(vm_compute;auto)).
   split;[lia|]. apply (compute _ _ H 330083 2 193 390 (VExprCond (tap_expr 1 t) (node 330055) (RV.lit 2 0)) _ ltac:(unfold t;vm_compute;reflexivity)).
   destruct (pick st 1 t=?1) eqn:T.
   - pose proof (Gate O eq_refl) as F0. rewrite F0 in Y.
     pose proof (LoadLogic.mux _ _ H 330053 168 3 2 159374 (node 330044) (RV.lit 2 0) false _ _ ltac:(vm_compute;reflexivity)
       ltac:(lia) Y (PhysicalPc.get _ _ H 330044 2 162 396 ltac:(vm_compute;auto)) Z0) as M.
     pose proof (mux_value _ _ H 330054 2 190 129 (tap_expr 1 t) 330053 381717 0 ltac:(unfold t;vm_compute;reflexivity)
       ltac:(lia) ltac:(lia) A (proj2 M) (U 381717 8%nat 1121%nat ltac:(vm_compute;reflexivity))) as J.
     pose proof (proj2 (PtwAddress.inactive d st H U 330055 191 111 160023 381718 330054 1122 2 0
       ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) X ltac:(split;[lia|exact J]))) as K.
     unfold ev,RV.resize,RV.cast,node in *. cbn [evalExpr] in *. rewrite A,K. reflexivity.
   - destruct D as [_ K]. unfold ev,RV.resize,RV.cast,node in *. cbn [evalExpr] in *. rewrite A,K. reflexivity. }
 destruct (F 160023) eqn:C.
 - exact (LoadLogic.mux _ _ H 330093 197 80 2 160023 (RV.lit 2 0) (node 330084) true _ _
     ltac:(vm_compute;reflexivity) ltac:(lia) X Z0 (PhysicalPc.get _ _ H 330084 2 196 45 ltac:(vm_compute;auto))).
 - exact (LoadLogic.mux _ _ H 330093 197 80 2 160023 (RV.lit 2 0) (node 330084) false _ _
     ltac:(vm_compute;reflexivity) ltac:(lia) X Z0 (G eq_refl)).
Qed.
End Local.
End PipelineFetchSlow.
