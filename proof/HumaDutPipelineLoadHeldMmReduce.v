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
From Huma Require Import HumaDutPipelineLoadHeldMmFinal HumaDutPipelineLoadSplit
 HumaDutPipelineLoadHeldWindow HumaDutPipelineLoadHeldAutomatic HumaDutExLoadRetire.
From Huma Require Import HumaDutPipelineLoadHeldMmSplit HumaDutPipelineLoadHeldMmHistory
 HumaDutPipelineLoadHeldMmGates HumaDutPipelineLoadHeldMmReq HumaDutPipelineLoadHeldMmExact
 HumaDutExLoadPort HumaDutExLoadMeta HumaDutExLoadArray HumaDutExLoadAgUpdate HumaDutExLoadAgHistory
 HumaDutExLoadAgFinal HumaDutLoadHistory HumaDutPipelineLoadField HumaDutPipelinePulseFinal
 HumaDutPriority HumaDutStqFastTypeQNoA HumaDutLdEnable HumaDutLdOwnerHistory HumaDutStore.
From Huma Require Import HumaDutPipelineLoadHeldMmOwner HumaDutPipelineLoadHeldMmEnv.
Module PipelineLoadHeldMmReduce.
Import PipelineLoadHeldMmSplit PipelineLoadHeldMmHistory PipelineLoadHeldMmReq PipelineLoadHeldMmAxi
 PipelineLoadHeldMmOwner PipelinePeripheral.
Definition narrow op f:=
 ((op=?4099) && ((f=?0) || (f=?4))) || ((op=?20483) && (f=?4)).
Lemma accepts op f x:narrow op f=true -> valid op (convert f x).
Proof.
 unfold narrow. rewrite !orb_true_iff,!andb_true_iff,!orb_true_iff,!Z.eqb_eq.
 intros [[-> [->| ->]]|[-> ->]].
 - pose proof (PipelineLoadHeldMmFinal.same 3 0 x eq_refl) as X.
   cbn [valid Z.eqb Pos.eqb] in X |- *. lia.
 - pose proof (PipelineLoadHeldMmFinal.same 16387 4 x eq_refl) as X.
   cbn [valid Z.eqb Pos.eqb] in X |- *. lia.
 - pose proof (PipelineLoadHeldMmFinal.same 16387 4 x eq_refl) as X.
   cbn [valid Z.eqb Pos.eqb] in X |- *. lia.
Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Let n:=ExLoadRetire.robno old i.
Let op:=LoadHistory.key x.
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N0:StqFastTypeQNoA.rv32im s (S j).
Let N:StqFastTypeQNoA.rv32im s j:=fun a m T=>N0 a m (Nat.lt_trans _ _ _ T (Nat.lt_succ_diag_r j)).
Hypothesis Tr:LdEnable.trap old=false.
Hypothesis K:LoadHistory.loads op=true.
Definition boundary k q p:=
 let d:=fst(s p) in
 (flag (env p) 9=true -> flag d 194018=true -> valid op (word (env p) 10)) /\
 (flag d 194014=false -> flag d 271549=false -> forall u,issue s u p ->
 ~stable s u k q -> let f:=code (fst(s u)) in
 narrow op f=false -> op<>3+4096*f -> valid op (convert f (word d 268488))).
Definition checks:=op<>8195 -> bitSlice x 7 12<>0 -> forall k b,ExLoadLast.final s j n k b ->
 let q:=ExLoadAgIssue.slot (fst(s k)) b in forall t,source s k q t -> boundary k q (t-2)%nat.
Theorem exact:PipelineLoadHeldMmExact.checks env s j <-> checks.
Proof.
 split.
 - intros F _ Z k b Fin q t S0.
   specialize (F Z k b Fin t S0). set (p:=(t-2)%nat) in *.
   assert (Time:(p<=k)%nat).
   { unfold p. destruct S0 as [_ S0]. destruct (PipelineLoadWordMux.device _ _);[lia|destruct S0 as [[U _] _];lia]. }
   destruct (PipelineLoadHeldMmEnv.pins _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L ltac:(destruct Fin;lia))) as [A B].
   unfold PipelineLoadHeldMmExact.boundary in F. cbv zeta in F. unfold boundary. cbv zeta.
   split.
   + intros _ R. rewrite B in R. apply andb_prop in R as [U V]. rewrite U in F. exact (F (proj1 (negb_true_iff _) V)).
   + intros U W u I _ Y D. rewrite U in F. exact (F W u I D).
 - intros F Z k b Fin t S0. unfold PipelineLoadHeldMmExact.boundary. cbv zeta. fold i x op.
   destruct (Z.eq_dec op 8195) as [O|O].
   { rewrite O. destruct (flag _ _);intros;exact I. }
   set (p:=(t-2)%nat).
   destruct (F O Z k b Fin t S0) as [Local Axi]. fold p in Local,Axi.
   assert (Time:(p<=k)%nat).
   { unfold p. destruct S0 as [_ S0]. destruct (PipelineLoadWordMux.device _ _);[lia|destruct S0 as [[U _] _];lia]. }
   destruct (flag (fst(s p)) 194014) eqn:U.
   + intros W. destruct (PipelineLoadHeldMmEnv.pins _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L ltac:(destruct Fin;lia))) as [A B].
     rewrite U,W in B. rewrite A in U. exact (Local (proj2 (andb_prop _ _ U)) B).
   + intros W u I D. destruct (narrow op (code (fst(s u)))) eqn:C;[exact (accepts _ _ _ C)|].
     refine (Axi eq_refl W u I _ C D). intro X. apply D.
     exact (PipelineLoadHeldMmOwner.matches _ _ _ _ L E N Tr K k b u Fin ltac:(destruct I;lia) X).
Qed.
End Report.
End PipelineLoadHeldMmReduce.
