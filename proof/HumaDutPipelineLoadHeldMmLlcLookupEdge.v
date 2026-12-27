From Huma Require Import HumaDutResultCheck.
From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutGuard HumaDutLoadCore HumaDutNpcDeepLdKeep HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdMask HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuClean HumaDutPipelineLoadChannel HumaDutExLoadQueue
 HumaDutTrace HumaDutWbRobRetained HumaDutExLoadAgIssue HumaDutExLoadLast.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutInput HumaDutRetire HumaDutMatchDecodeBus
 HumaDutExLoadResponse HumaDutReadRoute HumaDutPipelineLoadDevicePort HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState.
From Huma Require Import HumaDutEdge HumaNative HumaDutSelect. 
Import LoadLogic ExLoadMux NpcDeepLdEval NpcBankCheck Select.
From Huma Require Import HumaDutMatchFtqLogic HumaDutStore.
Import NativeStore MatchFtqBus.
From Huma Require Import HumaDutLoadAddress HumaDutStqWrite HumaDutCapture.
Import StqWrite.
From Huma Require Import HumaDutPipelineLoadHeldMmHistory.
Module PipelineLoadHeldMmLlcLookupEdge.
Lemma hold d st (H:observed d st):flag st 195036=true ->
 flag st 196784=false -> flag st 198340=false -> flag st 268690=true.
Proof.
 assert (W195035:atwidth (L 195035 307 141) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W195034:atwidth (L 195034 419 397) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D195036:drives (L 195036 425 109) 1 (VExprBinOp VBinLOr (node 195035) (node 195034))) by (vm_compute;reflexivity).
 assert (X195036:flag st 195036=flag st 195035 || flag st 195034).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D195036).
   pose proof (tap_bit _ _ H _ _ _ W195035) as T195035. cbv [id] in T195035. unfold PhysicalGuard.read in T195035.
   pose proof (tap_bit _ _ H _ _ _ W195034) as T195034. cbv [id] in T195034. unfold PhysicalGuard.read in T195034.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T195035,T195034. destruct (flag st 195035),(flag st 195034);reflexivity. }
 assert (W268690:atwidth (L 268690 872 12) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W195043:atwidth (L 195043 304 231) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D195035:drives (L 195035 307 141) 1 (VExprBinOp VBinLAnd (node 268690) (node 195043))) by (vm_compute;reflexivity).
 assert (X195035:flag st 195035=flag st 268690 && flag st 195043).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D195035).
   pose proof (tap_bit _ _ H _ _ _ W268690) as T268690. cbv [id] in T268690. unfold PhysicalGuard.read in T268690.
   pose proof (tap_bit _ _ H _ _ _ W195043) as T195043. cbv [id] in T195043. unfold PhysicalGuard.read in T195043.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T268690,T195043. destruct (flag st 268690),(flag st 195043);reflexivity. }
 assert (W196784:atwidth (L 196784 319 96) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W198340:atwidth (L 198340 418 7) 1) by (vm_compute;repeat constructor;discriminate).
 assert (D195034:drives (L 195034 419 397) 1 (VExprBinOp VBinLOr (node 196784) (node 198340))) by (vm_compute;reflexivity).
 assert (X195034:flag st 195034=flag st 196784 || flag st 198340).
 { apply ReadRoute.bit_value with (d:=d). apply (compute _ _ H _ _ _ _ _ _ D195034).
   pose proof (tap_bit _ _ H _ _ _ W196784) as T196784. cbv [id] in T196784. unfold PhysicalGuard.read in T196784.
   pose proof (tap_bit _ _ H _ _ _ W198340) as T198340. cbv [id] in T198340. unfold PhysicalGuard.read in T198340.
   unfold ev,node,RV.resize,RV.cast;cbn [evalExpr]. rewrite T196784,T198340. destruct (flag st 196784),(flag st 198340);reflexivity. }
 rewrite X195036,X195035,X195034. intros A B C. rewrite B,C,orb_false_r in A. exact (proj1 (andb_prop _ _ A)).
Qed.
Lemma forward init env s p:DutTrace.legal init env s (S p) ->
 flag (fst(s(S p))) 268690=true -> word (fst(s(S p))) 268688=3 ->
 let st:=fst(s p) in (0<p)%nat /\
 ((word st 198345=3 /\ word (fst(s(S p))) 268685=word st 198376) \/
 (flag st 268690=true /\ word st 268688=3 /\ word (fst(s(S p))) 268685=word st 268685)).
Proof.
 intros T. pose proof (DutEdge.previous _ _ _ _ T) as L0. destruct (DutInput.at_edge _ _ _ _ L0) as [g [H [I J]]]. set (st:=fst(s p)) in *.
 assert (A:forall k w pn n,row_at inputs pn n=Some (RV.Eqn k w false None (RV.resize w (RV.lit 1 0))) ->
    good g st w (node k) (word (env p) k)).
 { intros k w pn n X. destruct (J _ _ _ X) as [z [B Z]].
   change (sfind k (env p)=value w z) in Z. unfold word. rewrite Z. split;[exact B|exact (eq_trans (I _ _ _ X) Z)]. }
 destruct (DutEdge.at_edge _ _ _ _ T) as [d [D G]].
 assert (Run:PhysicalGuard.read g st 2 (MatchDecodeBus.powered (env p))).
 { destruct (J _ _ _ Retire.reset_row) as [z [B Z]].
   change (0<=z<2) in B. change (sfind 2 (env p)=value 1 z) in Z.
   unfold MatchDecodeBus.powered,flag,word. rewrite Z. pose proof (eq_trans (I _ _ _ Retire.reset_row) Z) as V.
   assert (z=0 \/ z=1) as [-> | ->] by lia;exact V. }
 assert (W195036:atwidth (L 195036 425 109) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W196784:atwidth (L 196784 319 96) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W198340:atwidth (L 198340 418 7) 1) by (vm_compute;repeat constructor;discriminate).
 assert (W198345:atwidth (L 198345 436 321) 2) by (vm_compute;repeat constructor;discriminate).
 assert (W198376:atwidth (L 198376 441 1060) 4) by (vm_compute;repeat constructor;discriminate).
 assert (W195054:atwidth (L 195054 338 82) 4) by (vm_compute;repeat constructor;discriminate).
 assert (W268688:atwidth (L 268688 872 10) 2) by (vm_compute;repeat constructor;discriminate).
 assert (W268685:atwidth (L 268685 872 7) 4) by (vm_compute;repeat constructor;discriminate).
 assert (I379477:row_at inputs 7 1131=Some (RV.Eqn 379477 4 false None (RV.resize 4 (RV.lit 1 0)))) by (vm_compute;reflexivity).
 assert (I379478:row_at inputs 7 1132=Some (RV.Eqn 379478 2 false None (RV.resize 2 (RV.lit 1 0)))) by (vm_compute;reflexivity).
 assert (XTap:Bus.proper 1 (Tap 196787 4 (Some 1) 332 76)) by (vm_compute;repeat constructor;discriminate).
 pose proof (good_tap _ _ H 1 _ ltac:(lia) XTap) as Q.
 pose proof (LoadAddress.combine g st 1 1 (RV.lit 1 0) _ 0 _ ltac:(lia) ltac:(lia) ltac:(split;[lia|reflexivity]) Q) as NY.
 assert (Small:parts 0 (pick st 1 (Tap 196787 4 (Some 1) 332 76)) 1 1<>3).
 { destruct Q as [B _]. set (a:=pick _ _ _) in *. change (0<=a<2) in B. assert (a=0 \/ a=1) as [->| ->] by lia;discriminate. }
 assert (D323232:drives (L 323232 428 91) 1 (VExprCond (node 2) (node 195036) (RV.lit 1 0))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D323232) as W323232.
 pose proof (ExLoadResponse.conditional _ _ H _ 1 _ _ _ _ _ 0 ltac:(lia) D323232
  Run (PhysicalPc.get _ _ H _ _ _ _ W195036) ltac:(split;[lia|reflexivity])) as X323232. cbv [id] in X323232.
 assert (D323217:drives (L 323217 445 888) 4 (VExprCond (node 198340) (node 198376) (node 268685))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D323217) as W323217.
 pose proof (ExLoadResponse.conditional _ _ H _ 4 _ _ _ _ _ _ ltac:(lia) D323217
  (tap_bit _ _ H _ _ _ W198340) (PhysicalPc.get _ _ H _ _ _ _ W198376) (PhysicalPc.get _ _ H _ _ _ _ W268685)) as X323217. cbv [id] in X323217.
 assert (D323218:drives (L 323218 448 213) 4 (VExprCond (node 196784) (node 379477) (node 323217))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D323218) as W323218.
 pose proof (ExLoadResponse.conditional _ _ H _ 4 _ _ _ _ _ _ ltac:(lia) D323218
  (tap_bit _ _ H _ _ _ W196784) (A _ _ _ _ I379477) (PhysicalPc.get _ _ H _ _ _ _ W323217)) as X323218. cbv [id] in X323218.
 assert (D323225:drives (L 323225 451 584) 4 (VExprCond (node 196784) (node 195054) (node 323218))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D323225) as W323225.
 pose proof (ExLoadResponse.conditional _ _ H _ 4 _ _ _ _ _ _ ltac:(lia) D323225
  (tap_bit _ _ H _ _ _ W196784) (PhysicalPc.get _ _ H _ _ _ _ W195054) (PhysicalPc.get _ _ H _ _ _ _ W323218)) as X323225. cbv [id] in X323225.
 assert (D323219:drives (L 323219 439 456) 2 (VExprCond (node 198340) (node 198345) (node 268688))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D323219) as W323219.
 pose proof (ExLoadResponse.conditional _ _ H _ 2 _ _ _ _ _ _ ltac:(lia) D323219
  (tap_bit _ _ H _ _ _ W198340) (PhysicalPc.get _ _ H _ _ _ _ W198345) (PhysicalPc.get _ _ H _ _ _ _ W268688)) as X323219. cbv [id] in X323219.
 assert (D323220:drives (L 323220 441 1057) 2 (VExprCond (node 196784) (node 379478) (node 323219))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D323220) as W323220.
 pose proof (ExLoadResponse.conditional _ _ H _ 2 _ _ _ _ _ _ ltac:(lia) D323220
  (tap_bit _ _ H _ _ _ W196784) (A _ _ _ _ I379478) (PhysicalPc.get _ _ H _ _ _ _ W323219)) as X323220. cbv [id] in X323220.
 assert (D323226:drives (L 323226 445 885) 2 (VExprCond (node 196784) (join 2 1 (RV.lit 1 0) (tap_expr 1 (Tap 196787 4 (Some 1) 332 76))) (node 323220))) by (vm_compute;reflexivity).
 pose proof (width_of _ _ _ D323226) as W323226.
 pose proof (ExLoadResponse.conditional _ _ H _ 2 _ _ _ _ _ _ ltac:(lia) D323226
  (tap_bit _ _ H _ _ _ W196784) NY (PhysicalPc.get _ _ H _ _ _ _ W323220)) as X323226. cbv [id] in X323226.
 assert (F268690:Capture.ff 1 (direct (L 268690 872 12) 1) (direct (L 323232 428 91) 1)) by (vm_compute;repeat constructor;discriminate).
 pose proof (Capture.capture _ _ _ D G _ _ _ F268690) as U268690.
 change (word (fst(s(S p))) 268690=word st 323232) in U268690.
 assert (F268688:Capture.ff 2 (direct (L 268688 872 10) 2) (direct (L 323226 445 885) 2)) by (vm_compute;repeat constructor;discriminate).
 pose proof (Capture.capture _ _ _ D G _ _ _ F268688) as U268688.
 change (word (fst(s(S p))) 268688=word st 323226) in U268688.
 assert (F268685:Capture.ff 4 (direct (L 268685 872 7) 4) (direct (L 323225 451 584) 4)) by (vm_compute;repeat constructor;discriminate).
 pose proof (Capture.capture _ _ _ D G _ _ _ F268685) as U268685.
 change (word (fst(s(S p))) 268685=word st 323225) in U268685.
 unfold flag at 1. cbv zeta. fold st.
 rewrite U268690,U268688,U268685,X323232,X323226,X323220,X323219,X323225,X323218,X323217.
 destruct (MatchDecodeBus.powered (env p)) eqn:P;[|discriminate].
 intros V M. split;[exact (PipelineLoadHeldMmHistory.positive _ _ _ _ L0 P)|].
 clear - V M Small H. destruct (flag st 196784) eqn:W;[exfalso;exact (Small M)|].
 destruct (flag st 198340) eqn:B.
 - left. split;[exact M|reflexivity].
 - right. exact (conj (hold _ _ H V W B) (conj M eq_refl)).
Qed.
Lemma origin init env s k:DutTrace.legal init env s k -> (0<k)%nat ->
 flag (fst(s k)) 268690=true -> word (fst(s k)) 268688=3 ->
 exists t,(0<t<k)%nat /\ word (fst(s t)) 198345=3 /\ word (fst(s k)) 268685=word (fst(s t)) 198376.
Proof.
 induction k as [|k IH];intros T P V M;[lia|].
 destruct (forward _ _ _ _ T V M) as [Q [A|[A [B C]]]].
 - exists k;split;[lia|exact A].
 - destruct (IH (DutEdge.previous _ _ _ _ T) Q A B) as (t&U&W&X).
   exists t. split;[lia|]. split;[exact W|now rewrite C].
Qed.
End PipelineLoadHeldMmLlcLookupEdge.
