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
Module PipelineFetchSlowCode.
Section Local.
Variables d st:State.
Hypotheses (H:observed d st) (U:routed d st).
Local Notation B:=(PhysicalGuard.read d st).
Local Notation F:=(flag st).
Local Notation G:=(good d st).
Hypothesis C:controls st.
Lemma code:word st 330093=if F 160024 then (if F 160041 then 2 else 1) else 0.
Proof.
 destruct C as (A81&A82&A83&A114&A23&Ap&A37).
 pose proof (tap_bit _ _ H 160023 124 355 ltac:(vm_compute;auto)) as C160023. rewrite A23 in C160023.
 pose proof (tap_bit _ _ H 159374 119 291 ltac:(vm_compute;auto)) as C159374. rewrite A37 in C159374.
 pose proof (RobFlags.bit_at _ _ H request ltac:(vm_compute;repeat constructor;discriminate)) as C330097. rewrite Ap in C330097.
 change (ev d st (tap_expr 1 request)=value 1 1) in C330097.
 pose proof (tap_bit _ _ H 160024 115 401 ltac:(vm_compute;auto)) as C160024.
 assert (V330041:G 2 (node 330041) (if F 160024 then (if F 160041 then 2 else 1) else 0)).
 { destruct (F 160024).
   - pose proof (tap_bit _ _ H 160041 122 282 ltac:(vm_compute;auto)) as Test.
     assert (Z0:G 1 (RV.lit 1 0) 0) by (split;[lia|reflexivity]).
     assert (Z1:G 1 (RV.lit 1 1) 1) by (split;[lia|reflexivity]).
     pose proof (LoadLogic.mux _ _ H 330015 124 381 1 160041 (RV.lit 1 1) (RV.lit 1 0) _ 1 0 ltac:(vm_compute;reflexivity) ltac:(lia) Test Z1 Z0) as V330015.
     pose proof (LoadLogic.mux _ _ H 330020 124 382 1 160041 (RV.lit 1 0) (RV.lit 1 1) _ 0 1 ltac:(vm_compute;reflexivity) ltac:(lia) Test Z0 Z1) as V330020.
 pose proof (chosen _ _ H U 1 330016 129 909 (node 160024) 330015 381690 1094 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) C160024 V330015) as V330016.
 pose proof (chosen _ _ H U 1 330017 131 213 (node 159374) 330016 381691 1095 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) C159374 V330016) as V330017.
 pose proof (chosen _ _ H U 1 330018 133 626 (tap_expr 1 request) 330017 381692 1096 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) C330097 V330017) as V330018.
 pose proof (PtwAddress.inactive _ _ H U 330019 156 357 160023 381693 330018 1097 1 _ ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) C160023 V330018) as V330019.
 pose proof (chosen _ _ H U 1 330021 129 910 (node 160024) 330020 381694 1098 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) C160024 V330020) as V330021.
 pose proof (chosen _ _ H U 1 330022 131 214 (node 159374) 330021 381695 1099 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) C159374 V330021) as V330022.
 pose proof (chosen _ _ H U 1 330023 133 627 (tap_expr 1 request) 330022 381696 1100 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) C330097 V330022) as V330023.
 pose proof (PtwAddress.inactive _ _ H U 330024 156 358 160023 381697 330023 1101 1 _ ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) C160023 V330023) as V330024.
     refine (LoadLogic.mux _ _ H 330041 157 326 2 160024 (join 2 1 (node 330019) (node 330024)) (RV.lit 2 0)
      true (if F 160041 then 2 else 1) 0 ltac:(vm_compute;reflexivity) ltac:(lia) C160024 _ ltac:(split;[lia|reflexivity])).
     destruct V330019 as [_ Hi],V330024 as [_ Lo]. split;[destruct (F 160041);lia|].
     unfold ev,join,RV.cast in *. cbn [evalExpr] in *. rewrite Hi,Lo. destruct (F 160041);reflexivity.
   - refine (LoadLogic.mux _ _ H 330041 157 326 2 160024 (join 2 1 (node 330019) (node 330024)) (RV.lit 2 0)
      false (ArbBus.val st (ArbBus.Cat (ArbBus.Wire 1 (Tap 330019 1 None 156 357)) (ArbBus.Wire 1 (Tap 330024 1 None 156 358)))) 0 ltac:(vm_compute;reflexivity) ltac:(lia) C160024 _ ltac:(split;[lia|reflexivity])).
     exact (ArbBus.evaluate _ _ (ArbBus.Cat (ArbBus.Wire 1 (Tap 330019 1 None 156 357)) (ArbBus.Wire 1 (Tap 330024 1 None 156 358))) H ltac:(vm_compute;repeat constructor;discriminate)). }
 pose proof (chosen _ _ H U 2 330042 160 447 (node 159374) 330041 381709 1113 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) C159374 V330041) as V330042.
 pose proof (chosen _ _ H U 2 330043 161 500 (tap_expr 1 request) 330042 381710 1114 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) C330097 V330042) as V330043.
 pose proof (PtwAddress.inactive _ _ H U 330044 162 396 160023 381711 330043 1115 2 _ ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) C160023 V330043) as V330044.
 pose proof (on_zero _ _ H 2 330053 168 3 (node 159374) 330044 _ ltac:(vm_compute;reflexivity) ltac:(lia) C159374 V330044) as V330053.
 pose proof (chosen _ _ H U 2 330054 190 129 (tap_expr 1 request) 330053 381717 1121 _ ltac:(vm_compute;reflexivity) ltac:(vm_compute;reflexivity) ltac:(lia) C330097 V330053) as V330054.
 pose proof (PtwAddress.inactive _ _ H U 330055 191 111 160023 381718 330054 1122 2 _ ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) C160023 V330054) as V330055.
 pose proof (on_zero _ _ H 2 330083 193 390 (tap_expr 1 request) 330055 _ ltac:(vm_compute;reflexivity) ltac:(lia) C330097 V330055) as V330083.
 pose proof (PtwAddress.inactive _ _ H U 330084 196 45 160023 381736 330083 1140 2 _ ltac:(vm_compute;reflexivity) ltac:(lia) ltac:(vm_compute;reflexivity) C160023 V330083) as V330084.
 pose proof (LoadLogic.mux d st H 330093 197 80 2 160023 (RV.lit 2 0) (node 330084) false 0 _ ltac:(vm_compute;reflexivity) ltac:(lia) C160023 ltac:(split;[lia|reflexivity]) V330084) as V330093.
 exact (MatchFtqBus.same _ _ _ _ _ V330093).
Qed.
End Local.
End PipelineFetchSlowCode.
