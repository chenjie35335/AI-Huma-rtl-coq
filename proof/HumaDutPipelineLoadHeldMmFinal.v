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
From Huma Require Import HumaDutPipelineLoadHeldMmClock HumaDutPipelineLoadHeldMmFlag
 HumaDutPipelineLoadHeldMmCtl HumaDutPipelineLoadHeldMmAxi HumaDutPipelineLoadHeldMmPm
 HumaDutPipelinePeripheral HumaDutLoadHistory HumaDutGprOrigin HumaDutGprOriginMatch
 HumaDutSlots HumaDutPipelineLoadBoundary HumaDutExMulProduct HumaDutPipelineLoadExtract.
Module PipelineLoadHeldMmFinal.
Import PipelineLoadHeldMmAxi PipelineLoadHeldMmPm PipelineLoadExtract PipelinePeripheral.
Lemma zero k:valid k 0.
Proof. unfold valid. repeat destruct (_=?_);simpl;auto;lia. Qed.
Lemma same k i x:k=3+4096*i -> valid k (convert i x).
Proof.
 intros E. unfold valid.
 destruct (k=?3) eqn:A;[apply Z.eqb_eq in A;assert (i=0) by lia;subst i;change (0<=extend 8 x<128 \/ 4294967168<=extend 8 x<4294967296)|].
 2:destruct (k=?4099) eqn:B;[apply Z.eqb_eq in B;assert (i=1) by lia;subst i;change (0<=extend 16 x<32768 \/ 4294934528<=extend 16 x<4294967296)|].
 3:destruct (k=?16387) eqn:C;[apply Z.eqb_eq in C;assert (i=4) by lia;subst i;exact (bitSlice_bounds 0 8 x)|].
 3:destruct (k=?20483) eqn:D;[apply Z.eqb_eq in D;assert (i=5) by lia;subst i;exact (bitSlice_bounds 0 16 x)|exact I].
 all:unfold extend,high; rewrite !bitSlice_alt by lia;unfold bitSlice';rewrite Z.div_1_r;
 destruct (_=?1) eqn:H;[apply Z.eqb_eq in H|apply Z.eqb_neq in H];
 rewrite ExMulProduct.parts_add by (try lia;apply Z.mod_pos_bound;lia).
 all:repeat match goal with |- context [2 ^ ?n] => let v:=eval vm_compute in (2^n) in change (2^n) with v end;
 repeat match type of H with context [2 ^ ?n] => let v:=eval vm_compute in (2^n) in change (2^n) with v in H end.
 1,2:pose proof (Z.div_mod x 128 ltac:(lia));pose proof (Z.div_mod (x/128) 2 ltac:(lia));pose proof (Z.div_mod x 256 ltac:(lia));pose proof (Z.div_div x 128 2 ltac:(lia) ltac:(lia)) as D;change (128*2) with 256 in D;pose proof (Z.mod_pos_bound x 128 ltac:(lia));pose proof (Z.mod_pos_bound (x/128) 2 ltac:(lia));lia.
 all:pose proof (Z.div_mod x 32768 ltac:(lia));pose proof (Z.div_mod (x/32768) 2 ltac:(lia));pose proof (Z.div_mod x 65536 ltac:(lia));pose proof (Z.div_div x 32768 2 ltac:(lia) ltac:(lia)) as D;change (32768*2) with 65536 in D;pose proof (Z.mod_pos_bound x 32768 ltac:(lia));pose proof (Z.mod_pos_bound (x/32768) 2 ltac:(lia));lia.
Qed.
Definition boundary k i st:=
 if flag st 194014 then flag st 157125=false -> valid k (word i 10)
 else flag st 271549=false -> k<>3+4096*word st 271545 ->
 valid k (convert (word st 271545) (word st 268488)).
Definition check (env:nat->State) (s:nat->IFF) j t:=
 let k:=LoadHistory.key (GprOriginMatch.insn (GprOrigin.source s j (Slots.slot (env(S j))))) in
 let p:=(t-2)%nat in boundary k (env p) (fst(s p)).
Lemma source init env s p k:DutTrace.legal init env s (S(S p)) ->
 flag (fst(s(S(S p)))) 268369=true ->
 (valid k (word (fst(s(S(S p)))) 268370) <-> boundary k (env p) (fst(s p))).
Proof.
 intros L F. destruct (PipelineLoadHeldMmClock.stages _ _ _ _ L F) as [A B].
 pose proof (DutEdge.previous _ _ _ _ (DutEdge.previous _ _ _ _ L)) as M.
 rewrite B,(PipelineLoadHeldMmCtl.routed _ _ _ _ M A).
 unfold PipelineLoadHeldMmCtl.result,boundary.
 rewrite (PipelineLoadHeldMmAxi.formatted _ _ _ _ M). set (st:=fst(s p)).
 destruct (flag st 194014).
 - destruct (flag st 157125);[split;[discriminate|intro;apply zero]|tauto].
 - destruct (flag st 271549);[split;[discriminate|intro;apply zero]|].
   split;[auto|]. intros U. destruct (Z.eq_dec k (3+4096*word st 271545));[apply same;assumption|auto].
Qed.
Theorem exact init env s j t q:DutTrace.legal init env s t -> (0<t)%nat -> 0<=q<64 ->
 PipelineLoadWordMux.device (fst(s t)) q=true ->
 (PipelineLoadBoundary.formatted env s j t q <-> check env s j t).
Proof.
 intros L Time Q D. destruct t as [|p];[lia|].
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (PipelineLoadDevicePort.active _ _ _ H Q D) as V.
 assert (P:NpcDeepLdWindow.present s q (S p)=true).
 { unfold NpcDeepLdWindow.present,NpcDeepLdState.busy. unfold NpcDeepLdKeep.state in V. rewrite V. reflexivity. }
 pose proof (proj1 (NpcDeepLdWindow.powered _ _ _ _ q L Q P)) as T.
 destruct p as [|p];[lia|].
 unfold PipelineLoadBoundary.formatted,check;cbv zeta. rewrite D. replace (S(S p)-2)%nat with p by lia.
 exact (source _ _ _ _ _ L (PipelineLoadHeldMmFlag.held _ _ _ H Q D)).
Qed.
End PipelineLoadHeldMmFinal.
