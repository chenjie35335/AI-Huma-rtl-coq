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
From Huma Require Import HumaDutPtwNextBypass.
From Huma Require Import HumaDutPipelineFetchSlowPath.
Import PipelineFetchSlowPath.
From Huma Require Import HumaDutPipelineFetchSlowBits.
From Huma Require Import HumaDutPipelineFetchSlowBitValue.
Module PipelineFetchSlowAddress.
Import PipelineFetchSlowBits.
Import ArbBus StqWrite.
Section Address.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st) (C:controls st)
 (M:flag st 160024=true) (F:flag st 160041=false).
Lemma payload:word st 329866=val st packet.
Proof.
 destruct C as (A81&A82&A83&A114&A23&Ap&A37).
 pose proof (tap_bit _ _ H 160023 124 355 ltac:(vm_compute;auto)) as C160023. rewrite A23 in C160023.
 pose proof (tap_bit _ _ H 159374 119 291 ltac:(vm_compute;auto)) as C159374. rewrite A37 in C159374.
 pose proof (RobFlags.bit_at _ _ H request ltac:(vm_compute;repeat constructor;discriminate)) as C330097. rewrite Ap in C330097.
 change (ev d st (tap_expr 1 request)=value 1 1) in C330097.
 pose proof (tap_bit _ _ H 160024 115 401 ltac:(vm_compute;auto)) as C160024.
 rewrite M in C160024.
 destruct PtwSelect.controls as [D81 [D82 D83]].
 pose proof (tap_bit _ _ H _ _ _ D81) as C160081. rewrite A81 in C160081.
 pose proof (tap_bit _ _ H _ _ _ D82) as C160082. rewrite A82 in C160082.
 pose proof (tap_bit _ _ H _ _ _ D83) as C160083. rewrite A83 in C160083.
 pose proof (tap_bit _ _ H 160114 360 168 ltac:(vm_compute;auto)) as C160114. rewrite A114 in C160114.
 pose proof (tap_bit _ _ H 160041 122 282 ltac:(vm_compute;auto)) as Deny. rewrite F in Deny.
 pose proof (LoadLogic.mux d st H 330025 157 327 32 160041 (RV.lit 32 0) (expr packet)
    false 0 (val st packet) (proj2 cert) ltac:(lia) Deny ltac:(split;[lia|reflexivity]) (evaluate _ _ _ H (proj1 cert))) as V330025.
 pose proof (chosen _ _ H U 32 330027 160 448 (node 160024) 330025 381698 1102 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) C160024 V330025) as V330027.
 pose proof (chosen _ _ H U 32 330028 161 501 (node 159374) 330027 381699 1103 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) C159374 V330027) as V330028.
 pose proof (chosen _ _ H U 32 330029 162 397 (tap_expr 1 request) 330028 381700 1104 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) C330097 V330028) as V330029.
 pose proof (PtwAddress.inactive _ _ H U 330030 168 4 160023 381701 330029 1105 32 _ ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) C160023 V330029) as V330030.
 pose proof (on_zero _ _ H 32 330036 190 130 (node 160024) 330030 _ ltac:(vm_compute;reflexivity) ltac:(lia) C160024 V330030) as V330036.
 pose proof (chosen _ _ H U 32 330037 191 112 (node 159374) 330036 381706 1110 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) C159374 V330036) as V330037.
 pose proof (chosen _ _ H U 32 330038 193 391 (tap_expr 1 request) 330037 381707 1111 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) C330097 V330037) as V330038.
 pose proof (PtwAddress.inactive _ _ H U 330040 196 46 160023 381708 330038 1112 32 _ ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) C160023 V330038) as V330040.
 pose proof (on_zero _ _ H 32 330049 197 81 (node 159374) 330040 _ ltac:(vm_compute;reflexivity) ltac:(lia) C159374 V330040) as V330049.
 pose proof (chosen _ _ H U 32 330050 198 182 (tap_expr 1 request) 330049 381715 1119 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) C330097 V330049) as V330050.
 pose proof (PtwAddress.inactive _ _ H U 330051 217 189 160023 381716 330050 1120 32 _ ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) C160023 V330050) as V330051.
 pose proof (on_zero _ _ H 32 330081 221 705 (tap_expr 1 request) 330051 _ ltac:(vm_compute;reflexivity) ltac:(lia) C330097 V330051) as V330081.
 pose proof (PtwAddress.inactive _ _ H U 330082 246 139 160023 381735 330081 1139 32 _ ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) C160023 V330081) as V330082.
 pose proof (LoadLogic.mux d st H 330092 247 403 32 160023 (RV.lit 32 0) (node 330082) false 0 _ ltac:(vm_compute;reflexivity) ltac:(lia) C160023 ltac:(split;[lia|reflexivity]) V330082) as V330092.
 pose proof (on_zero _ _ H 32 329854 361 4 (node 160114) 330092 _ ltac:(vm_compute;reflexivity) ltac:(lia) C160114 V330092) as V329854.
 pose proof (PtwAddress.inactive _ _ H U 329855 365 300 160083 381576 329854 980 32 _ ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) C160083 V329854) as V329855.
 pose proof (PtwAddress.inactive _ _ H U 329857 378 368 160082 381577 329855 981 32 _ ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) C160082 V329855) as V329857.
 pose proof (PtwAddress.inactive _ _ H U 329858 380 518 160081 381578 329857 982 32 _ ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) C160081 V329857) as V329858.
 pose proof (LoadLogic.mux d st H 329732 434 4 32 160083 (expr PtwPacked.packet) (node 329858)
   false (val st PtwPacked.packet) _ (proj2 PtwPacked.cert) ltac:(lia) C160083
   (evaluate _ _ _ H (proj1 PtwPacked.cert)) V329858) as P.
  pose proof (PtwAddress.inactive d st H U 329734 436 961 160082 381495 329732 899 32 _
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) C160082 P) as Q.
  pose proof (PtwAddress.inactive d st H U 329735 440 625 160081 381496 329734 900 32 _
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) C160081 Q) as R.
  pose proof (LoadLogic.mux d st H 329852 444 88 32 160082 (RV.lit 32 0) (node 329735)
    false 0 _ ltac:(vm_compute;reflexivity) ltac:(lia) C160082 ltac:(split;[lia|reflexivity]) R) as S0.
  pose proof (PtwAddress.inactive d st H U 329853 447 577 160081 381575 329852 979 32 _
    ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) C160081 S0) as T.
  exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux d st H 329866 451 215 32 160081
    (expr (Cat (Wire 20 (Tap 158937 20 None 110 171)) (Zero 12))) (node 329853) false _ _
    ltac:(vm_compute;reflexivity) ltac:(lia) C160081
    (evaluate d st (Cat (Wire 20 (Tap 158937 20 None 110 171)) (Zero 12)) H
      ltac:(vm_compute;repeat constructor;discriminate)) T)).
Qed.

Theorem formula : bitSlice (word st 329866) 12 32 =
 PtwPpn.compose (word st 271561) (level st) (WalkIdle.req st).
Proof.
 pose proof (ArbBus.slice d st packet 22 10 (Some high) H (proj1 cert) ltac:(lia) ltac:(lia)
    ltac:(change (22+10<=32);lia) ltac:(reflexivity)) as X.
 change (cut (val st packet) 22 10=cut (word st 271561) 10 10) in X.
 rewrite payload. change (cut (val st packet) 12 20 = PtwPpn.compose (word st 271561) (level st) (WalkIdle.req st)).
 rewrite (PtwPpn.halves _ 12 ltac:(lia)).
 change (parts (cut (val st packet) 22 10) (cut (val st packet) 12 10) 10 10 =
   PtwPpn.compose (word st 271561) (level st) (WalkIdle.req st)).
 rewrite X,(PipelineFetchSlowBitValue.lower _ _ H U C M F). unfold PtwPpn.compose. destruct (level st).
 - pose proof (PtwLookupRecords.tag _ _ H) as Y.
   change (word st 158937=cut (WalkIdle.req st) 12 20) in Y.
   rewrite Y,!WalkPhase.nested by lia. reflexivity.
 - symmetry. rewrite <-(StqWrite.cut_zero _ 20 ltac:(lia)) at 1 || idtac.
   pose proof (proj1 (PhysicalPc.get d st H 271561 20 874 309 ltac:(vm_compute;auto))) as T.
   replace (word st 271561) with (cut (word st 271561) 0 20) at 1 by (rewrite cut_zero,Z.mod_small by lia;reflexivity).
   exact (PtwPpn.halves _ 0 ltac:(lia)).
Qed.
End Address.
End PipelineFetchSlowAddress.
