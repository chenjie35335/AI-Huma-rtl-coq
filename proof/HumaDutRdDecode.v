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
From Huma Require Import HumaDutBus HumaDutSlots HumaDutRetire HumaDutSlotsBank1
  HumaDutCapture HumaDutCapture1 HumaDutInput HumaDutWb HumaDutEdge.
Import Bus Capture.
From Huma Require Import HumaDutDest HumaDutSlotsBank3 HumaDutSlotsBank4
  HumaDutCapture3 HumaDutEdgeRetire HumaDutCsrIrq HumaDutLoadCore.
From Huma Require Import HumaDutLdEnable HumaDutPriority.
Import LdEnable.
From Huma Require Import HumaDutLdTrace HumaDutCommit HumaDutCsrEvent HumaDutLoadHistory
  HumaDutLoadFetch HumaDutLoadDecode HumaDutLoadAddress HumaDutNpcFetch.
Import LoadLogic.
From Huma Require Import HumaDutReadTree HumaDutReadRoute HumaDutReadZero.
From Huma Require Import HumaDutPc. Import PhysicalPc.
From Huma Require Import HumaDutLdClass HumaDutResultRd.
From Huma Require Import HumaDutRobWrite HumaDutRobMask HumaDutWritePath HumaDutChecker
 HumaDutFetchLine HumaDutRobFlags HumaDutResultPath.
From Huma Require Import HumaDutSlotsBank0 HumaDutCapture0.
From Huma Require Import HumaDutNoWrite HumaDutResult HumaDutResultCommon HumaDutResultGraph
  HumaDutLdStep HumaDutWbBase HumaDutPrf.
Import NoWrite.
Module RdDecode.
Definition pattern x f :=
  match f with
  | Code => parts (parts 0 (bitSlice x 12 15) 17 3) (parts 0 (bitSlice x 0 7) 5 7) 20 12
  | Full => x
  | Fence => parts (bitSlice x 25 32) (parts 0 (bitSlice x 0 15) 10 15) 7 25
  | Short => parts 0 (bitSlice x 0 7) 25 7
  | Rtype => parts (bitSlice x 25 32)
      (parts (parts 0 (bitSlice x 12 15) 10 3) (parts 0 (bitSlice x 0 7) 5 7) 13 12) 7 25
  end.
Definition matches_word x t := lit t =? (pattern x (kind t) mod 2^32).
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma read f : ev d st (expr f) = value 32 (pattern (word st 209152) f).
Proof.
  destruct f;[exact (LoadLogic.decoded _ _ H)|
    exact (proj2 (PhysicalPc.get _ _ H 209152 32 197 62 ltac:(vm_compute;auto)))| | | ];
  cbn [expr pattern];unfold LdClass.short,LdClass.sfence,LdClass.opcode;
  repeat match goal with
  | |- ev _ _ _ = value _ (parts _ _ ?w ?n) =>
      refine (join_value d st w n _ _ _ _ ltac:(lia) ltac:(lia) _ _)
  | |- ev _ _ (tap_expr ?w ?t) = value _ _ =>
      exact (proj2 (good_tap _ _ H w t ltac:(lia) ltac:(vm_compute;repeat constructor;discriminate)))
  | |- ev _ _ _ = value _ 0 => reflexivity
  end.
Qed.
Lemma compare t : valid t -> flag st (pin t) = matches_word (word st 209152) t.
Proof.
  intros [T [C _]]. apply (ReadRoute.bit_value d st).
  apply (compute _ _ H _ _ _ _ _ _ T).
  pose proof (read (kind t)) as A.
  unfold test,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in A. rewrite A.
  set (x:=pattern (word st 209152) (kind t)) in *.
  change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z ((lit t mod 2^32) =? (x mod 2^32))))) =
    value 1 (Z.b2z (lit t =? x mod 2^32))).
  rewrite (Z.mod_small _ _ C). destruct (_ =? _);reflexivity.
Qed.
End Circuit.
End RdDecode.
