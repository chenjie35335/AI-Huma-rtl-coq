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
From Huma Require Import HumaDutCsrTrace HumaDutCsrRoute HumaDutCsrEvent
  HumaDutCsrSlots0 HumaDutCsrExact HumaDutCsrAlias HumaDutCsrReadonly
  HumaDutCsrWrite HumaDutCsrIrq HumaDutCsrStep HumaDutEdge.
Import CsrRoute PhysicalEvent.
From Huma Require Import HumaDutCsr HumaDutCsrCommands HumaDutLoadCore HumaDutLoadDecode
  HumaDutCsrSlots1 HumaDutCsrSlots2 HumaDutCsrSlots3 HumaDutCsrSlots4.
Import LoadLogic CsrCommands.
From Huma Require Import HumaDutBankRef HumaDutBankPins HumaDutEdgeRetire.
Import BankRef BankPins CsrWrite.
From Huma Require Import HumaDutBankDut HumaDutCsrPrecise HumaCsrBank HumaCsr.
Import PhysicalCsr.
Local Open Scope Z_scope.
From Huma Require Import HumaDutBankStep HumaDutCsrRead HumaDutCsrPins HumaDutLoadHistory
  HumaDutLoadFetch HumaDutRobFlags HumaDutReadRoute.
From Huma Require HumaEmbed.
From Huma Require Import HumaDutBankRead HumaDutTrapLogic HumaDutTrapAgreement HumaDutTrapPriority
  HumaDutTrapCases HumaDutLdEnable HumaDutInterrupt HumaDutRetire.
From Huma Require Import HumaDutPc HumaDutInput HumaDutSeqDecode.
From Huma Require Import HumaDutModeDut.
Import ModeDut.
From Huma Require Import HumaDutModeTrace.
From Huma Require Import HumaDutStatusBits HumaDutStatusData HumaDutStatusGate.
From Huma Require Import HumaDutArbMerge HumaDutWbBase.
From Huma Require Import HumaDutTrapNext HumaDutCsrNormalInject.
From Huma Require Import HumaCsrChecker HumaDutIrqEnabled.
From Huma Require Import HumaDutTrapNextWrite.
From Huma Require Import HumaDutIrqPack HumaDutIrqDeleg HumaDutIrqCapture HumaDutIrqCandidates.
From Huma Require Import HumaDutTrapNextReplay.
From Huma Require Import HumaDutTrapNextIrq HumaDutIrqSources HumaDutIrqWinner HumaDutIrqExact
 HumaDutIrqAllow HumaDutPriority HumaDutIrqVector HumaDutModeRef HumaDutIrqCoverage
 HumaDutEpcStep HumaDutSeip HumaDutVector HumaDutChecker HumaDutReadTrace.
From Huma Require Import HumaDutTrapNextAdmits.
From Huma Require Import HumaDutTrapNextVector HumaDutIrqMasks HumaDutIrqBits HumaDutIrqHold
  HumaDutModeEvent HumaDutCsrCause.
From Huma Require Import HumaDutTrapNextSeip HumaDutFtqPcRead HumaDutEpcTrace
  HumaDutIrqEpc HumaDutEpcRef HumaDutIrqTarget.
From Huma Require Import HumaDutTrapNextEpc HumaDutCauseRef HumaDutCauseStep.
From Huma Require Import HumaDutPipelineIrqReport HumaDutRedirect HumaDutTvec HumaDutNpcEvent HumaDutCapture HumaDutCapture0 HumaDutSlotsBank0 HumaDutRedirectStep.
Import Capture.
Module PipelineIrqTarget.
Import TrapNextAdmits TrapNextEpc.
Local Open Scope Z_scope.
Lemma pc_exact start env s j :
 DutTrace.legal start env s j ->
 let st:=fst(s j) in let i:=Slots.slot(env j) in
 PhysicalGuard.active st -> (passes st 24 <-> source st i nextpc=PhysicalPc.result st i).
Proof.
 intros L st i A. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Slots.on_trace _ _ _ _ L) as [_ S].
 destruct (PhysicalPc.reference d st H i A (S _ pc_checked)) as [B X].
 pose proof (read_at d st H 104644 32 105 116 _ ltac:(vm_compute;auto) (S _ nextpc_checked)) as Y.
 change (rd d st 104644 = value 32 (source st i nextpc)) in Y.
 pose proof (CsrPrecise.comparator d st H 837 659 103229 104644 100238 _ _ 32
   ltac:(vm_compute;reflexivity) Y X (proj1 (S _ nextpc_checked)) B) as Z0.
 pose proof (CsrAlias.driven H 115 28 334309 48 362394 ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as G.
 pose proof (CsrAlias.driven H 837 659 103229 49 362395 ltac:(vm_compute;auto) ltac:(vm_compute;auto)) as D.
 fold st in G,D.
 assert (A0 : DutTrace.signal st 362394 1 1).
 { destruct (CsrExact.report _ _ H A) as [U V]. split;[exact U|now rewrite G]. }
 change (Forall (DutTrace.guarded st) [(362394,362395)] <-> source st i nextpc=PhysicalPc.result st i).
 rewrite Forall_cons_iff. split.
 - intros [P _]. destruct (P A0) as [_ F]. cbn [snd] in F. rewrite D,Z0 in F.
   destruct (Z.eqb_spec (source st i nextpc) (PhysicalPc.result st i));[assumption|discriminate].
 - intro P. split;[|constructor]. intros _. split;[change (0<=1<2);lia|].
   cbn [snd]. now rewrite D,Z0,P,Z.eqb_refl.
Qed.
Definition actual x c := if x mod 2 =? 1 then (PhysicalPc.base x + c*4) mod 2^32 else x.
Import IrqVector.
Section Circuit.
Variables d st:State.
Hypothesis H:observed d st.
Lemma lane k p n a b pa na pb nb g pg ng t pt nt c pc nc :
  row_at cells p n = Some (assignment k 32 (VExprCond (node g) (node t) (node a))) ->
  row_at cells pg ng = Some (eqn g (VExprBinOp VBinLAnd (tap_expr 1 (Tap a 32 (Some 0) pa na)) (node b))) ->
  row_at cells pt nt = Some (assignment t 32 (VExprBinOp VBinAdd (base_expr a pa na) (delta c))) ->
  located pa na a 32 -> located pb nb b 1 -> located pt nt t 32 -> located pc nc c 4 ->
  flag st b = true ->
  word st k = actual (word st a) (word st c).
Proof.
  intros R Q W A B T C F.
  assert (P : proper 1 (Tap a 32 (Some 0) pa na)).
  { unfold proper. cbn [key size offset page index]. repeat split;try assumption;try lia. }
  pose proof (RobFlags.bit_at _ _ H _ P) as X.
  change (pick st 1 (Tap a 32 (Some 0) pa na)) with (bitSlice (word st a) 0 1) in X.
  rewrite bitSlice_alt in X by lia. unfold bitSlice' in X. rewrite Z.pow_0_r,Z.div_1_r in X.
  pose proof (tap_bit _ _ H _ _ _ B) as Y. rewrite F in Y.
  assert (G : PhysicalGuard.read d st g (word st a mod 2 =? 1)).
  { apply (compute _ _ H _ _ _ _ _ _ Q). unfold ev,RV.resize,RV.cast in *. cbn [evalExpr sfbits].
    unfold PhysicalGuard.read in Y. rewrite X. unfold node. cbn [evalExpr]. rewrite Y.
    change (2^(1-0)) with 2.
    destruct (Z.mod_pos_bound (word st a) 2 ltac:(lia)) as [Lo Hi].
    assert (L:word st a mod 2 = 0 \/ word st a mod 2 = 1) by lia. destruct L as [->| ->]; reflexivity. }
  pose proof (proj2 (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ _ R ltac:(lia) G
    (PhysicalPc.get _ _ H _ _ _ _ T) (PhysicalPc.get _ _ H _ _ _ _ A))) as U.
  unfold word at 1. rewrite (WbBase.observed_pin _ _ _ _ _ U). unfold actual.
  rewrite (Tvec.sum _ _ H _ _ _ _ _ _ _ W (aligned d st H _ _ _ A) (offset_value d st H _ _ _ C)).
  reflexivity.
Qed.
Theorem target : CsrIrq.taken st = true -> 
  Redirect.vector st = actual (Vector.tv st) (code st).
Proof.
  intro T. pose proof (IrqTarget.pending d st H T) as P.
  unfold Redirect.vector,Vector.tv,code. destruct (flag st 57020).
  - exact (lane 57108 359 97 235475 57007 848 834 104 633 57107 108 89 57106 358 139 57075 357 310
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) P).
  - exact (lane 57112 358 137 235477 57008 848 836 108 88 57111 114 776 57110 357 308 57096 356 167
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto)
      ltac:(vm_compute;auto) ltac:(vm_compute;auto) ltac:(vm_compute;auto) P).
Qed.
End Circuit.
Lemma address x c : 0<=x<2^32 -> 0<c<2^4 ->
 (actual x c=Tvec.address x c <-> x mod 4 = 0 \/ x mod 4 = 1).
Proof.
 intros B C. unfold actual,Tvec.address,PhysicalPc.base.
 rewrite <- (Z.mod_mod_divide x 4 2) by (exists 2;reflexivity).
 change (0<=x<4294967296) in B. change (0<c<16) in C. change (2^32) with 4294967296.
 pose proof (Z.mod_pos_bound x 4 ltac:(lia)).
 assert (L:x mod 4 = 0 \/ x mod 4 = 1 \/ x mod 4 = 2 \/ x mod 4 = 3) by lia.
 pose proof (Z.div_mod x 4 ltac:(lia)) as Eq.
 pose proof (Z.div_mod (x/4*4+c*4) 4294967296 ltac:(lia)) as Eq2.
 destruct L as [D|[D|[D|D]]];rewrite D;change (2 mod 2) with 0;change (0 mod 2) with 0;change (1 mod 2) with 1;change (3 mod 2) with 1;cbn [Z.eqb Pos.eqb];try tauto;rewrite (Z.mod_small (x/4*4+0) 4294967296 ltac:(lia));lia.
Qed.
Section Step.
Variables (start:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Hypothesis L:DutTrace.legal start env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Let A:PhysicalGuard.active st:=proj2 (EdgeRetire.active_iff _ _ _ _ L) E.
Lemma dispatch: CsrIrq.arbitration old st -> TrapAgreement.mismatch old=false ->
 (word st 208728 <> 0 \/ word st 99521 <> 0) -> LdEnable.trap old=true ->
 (passes st 24 <-> Redirect.vector old=PhysicalPc.result st i).
Proof.
 intros C M F K. pose proof (pc_exact _ _ _ _ L A) as W. fold st i in W. rewrite W.
 destruct (NpcEvent.trap_slot _ _ _ _ i L (proj1 (Slots.on_trace _ _ _ _ L)) (CsrIrq.event _ _ _ _ L C)
 F (proj2 (proj2 E))) as [_ U].
 unfold i in U. unfold st, i.
 rewrite (previous _ _ _ _ _ _ _ L nextpc_ff),U,(Redirect.on_trace _ _ _ _ (DutEdge.previous _ _ _ _ L) M).
 fold old. unfold Redirect.chosen. rewrite K. reflexivity.
Qed.
Hypothesis T:CsrIrq.taken old=true.
Lemma npc:routing s j -> no_tie old -> (passes st 24 <-> TrapNextVector.configured s j).
Proof.
 intros D N. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 destruct (Frame.at_edge _ _ _ _ (DutEdge.previous _ _ _ _ L)) as [p P].
 pose proof (proj2 (IrqExact.accepted _ _ _ _ i L E T)) as B. fold st in B.
 assert (C:CsrIrq.arbitration old st).
 { unfold CsrIrq.arbitration. rewrite T,B. split;congruence. }
 assert (M:TrapAgreement.mismatch old=false) by (unfold TrapAgreement.mismatch,TrapCases.conflict;rewrite T;reflexivity).
 assert (F:flag st 208728=true) by (rewrite (Interrupt.selected d st H A);exact B).
 assert (Y:word st 208728 <> 0) by (unfold flag in F;apply Z.eqb_eq in F;lia).
 assert (K:LdEnable.trap old=true) by (unfold LdEnable.trap;rewrite T;reflexivity).
 rewrite (dispatch C M (or_introl Y) K), (target p old P T).
 destruct (proj2 (code_iff _ _ _ _ i L E T) (conj D N)) as [R J]. fold old st in R,J.
 pose proof (proj2 (Vector.shared _ _ _ _ L) (eq_trans (IrqTarget.machine p old P T) R)) as V. fold st old in V.
 assert (G : word st 208710 = CsrIrq.cause st) by (unfold word;now rewrite (proj2 (CsrIrq.code d st H))).
 assert (X : 0<=Vector.tv old<2^32).
 { unfold Vector.tv. destruct (flag old 57020).
   - exact (proj1 (PhysicalPc.get p old P 235475 32 848 834 ltac:(vm_compute;auto))).
   - exact (proj1 (PhysicalPc.get p old P 235477 32 848 836 ltac:(vm_compute;auto))). }
 assert (Q:0<CsrIrq.cause st<2^4).
 { pose proof (proj1 (CsrIrq.code d st H)). unfold PhysicalEvent.raised in B.
   apply negb_true_iff in B. apply Z.eqb_neq in B. lia. }
 unfold PhysicalPc.result,PhysicalPc.branch. apply Z.eqb_neq in Y.
 rewrite Y,(Tvec.reference d st H),V,G,J,(address _ _ X Q).
 exact (TrapNextVector.available _ _ _ _ i L E).
Qed.
Theorem checker: PhysicalChecker.checked st <->
 routing s j /\ no_tie old /\ TrapNextVector.configured s j /\ TrapNextEpc.aligned st /\ Seip.stable (env j) old.
Proof.
 split.
 - intro C. destruct (proj1 (PipelineIrqReport.group _ _ _ _ L E T)
   (conj (port st 27 ltac:(lia) C) (conj (port st 40 ltac:(lia) C) (port st 45 ltac:(lia) C)))) as [D N].
   pose proof (proj1 (npc D N) (port st 24 ltac:(lia) C)) as V.
   destruct (proj1 (PipelineIrqReport.checker _ _ _ _ L E T V) C) as [_ [_ U]]. exact (conj D (conj N (conj V U))).
 - intros (D&N&V&U). exact (proj2 (PipelineIrqReport.checker _ _ _ _ L E T V) (conj D (conj N U))).
Qed.
End Step.
End PipelineIrqTarget.
