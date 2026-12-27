From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus HumaDutSlots.
Import Frame Bus.
From Huma Require Import HumaDutPriority HumaDutEdge.

From Huma Require Import HumaDutLoadCore.

Import LoadLogic.
From Huma Require Import HumaDutLoadHistory.

From Huma Require Import HumaDutGprOrigin.

From Huma Require Import HumaDutGprOriginMatch.
From Huma Require Import HumaDutStqFastTypeQNoA.

From Huma Require Import HumaDutPipelineLoadReport HumaDutIrqWinner.
From Huma Require Import HumaDutLoadCore.
From Huma Require Import HumaDutPipelineLoadPayload.

From Huma Require Import HumaDutExLoadAgHistory HumaDutExLoadAgFinal HumaDutExLoadAgIssue
 HumaDutExLoadLast HumaDutExLoadRetire HumaDutPipelineStorePhysical HumaDutPipelineLoadEffective
 HumaDutPipelineLoadPaHistory HumaDutPipelineLoadPaStep HumaDutPipelineLoadPaSelect
 HumaDutWbRobRetained.
From Huma Require Import HumaDutPipelineLoadPaReport HumaDutPipelineLoadPaWire
 HumaDutPipelineLoadPaMode HumaDutPipelineLoadPaMatch HumaDutPipelineLoadPaAccept
 HumaDutStqStaMode HumaDutStqFastTypeQPlain HumaDutLdOwnerRead HumaDutReadZero.
Module PipelineLoadPaRoute.
Definition mapped (st old:State) i q va :=
 forall l, PipelineLoadPaWire.winner st q l ->
 flag st (ReadZero.id (PipelineLoadPaWire.valid l))=true ->
 (StqStaMode.direct st=true -> StqStaMode.direct old=true) /\
 (StqStaMode.direct st=false -> word st (ReadZero.id (PipelineLoadPaMode.out_pa (PipelineLoadPaMode.row l)))=
    PipelineStorePhysical.compose old i va).
Lemma returned init env s k q n a p old i:
 DutTrace.legal init env s k -> StqFastTypeQPlain.no_atomic s k -> 0<=q<64 ->
 ExLoadAgHistory.paired s k q n a -> PipelineLoadPaHistory.last s q a k p ->
 let va:=PipelineLoadPaAccept.va (fst(s a)) q in
 mapped (fst(s p)) old i q va ->
 PipelineLoadPaSelect.addr (fst(s p)) q = PipelineStorePhysical.compose old i va.
Proof.
 intros L N B G [P [T _]] va R.
 destruct (Frame.at_edge _ _ _ _ (WbRobRetained.prefix _ _ _ _ p L ltac:(lia))) as [d H].
 destruct (PipelineLoadPaWire.at_port _ _ _ H B T) as (l&W&V&D).
 destruct (R _ W V) as [J M]. destruct W as [A [Z _]].
 rewrite D,(PipelineLoadPaMode.physical _ _ H _ A V).
 unfold PipelineLoadPaMode.selected.
 destruct (StqStaMode.direct (fst(s p))) eqn:E0;[|exact (M eq_refl)].
 unfold PipelineStorePhysical.compose. rewrite (J eq_refl).
 exact (PipelineLoadPaMatch.aligned _ _ _ _ _ _ _ _ _ L N B G P A Z).
Qed.
Section Report.
Variables (init:State) (env:nat->State) (s:nat->IFF) (j:nat).
Let old:=fst(s j).
Let st:=fst(s(S j)).
Let i:=Slots.slot (env(S j)).
Let x:=GprOriginMatch.insn (GprOrigin.source s j i).
Hypothesis L:DutTrace.legal init env s (S j).
Hypothesis E:Priority.event (env j) (env(S j)) old i.
Hypothesis N:StqFastTypeQNoA.rv32im s j.
Hypothesis F:word old 89879=0.
Hypothesis I:IrqWinner.admits old.
Hypothesis K:LoadHistory.loads (LoadHistory.key x)=true.

Hypothesis S0:PipelineLoadReport.safe env s j.

Definition supplied :=
 let q:=ExLoadRetire.robno old i in
 exists k b n a, ExLoadLast.final s j q k b /\
 let u:=ExLoadAgIssue.slot (fst(s k)) b in
 ExLoadAgHistory.paired s k u n a /\
 snd (ExLoadAgFinal.source s a u)=LoadHistory.funct3 (LoadHistory.key x) /\
 word (fst(s k)) (LdOwnerRead.ff u 8)=1 /\
 PipelineLoadPaAccept.va (fst(s a)) u=PipelineLoadEffective.address env s j /\
 forall p,PipelineLoadPaHistory.last s u a k p ->
 mapped (fst(s p)) old i u (PipelineLoadEffective.address env s j).
Theorem issued : supplied -> PipelineLoadPaReport.issued env s j.
Proof.
 intros (k&b&n&a&F0&A&T&Y&Z&D).
 pose proof (WbRobRetained.prefix _ _ _ _ k L ltac:(destruct F0;lia)) as P.
 destruct (ExLoadAgIssue.owner _ _ _ _ _ _ P (proj1 (proj2 F0))) as [Q _].
 destruct (PipelineLoadPaHistory.history _ _ _ _ _ _ _ P Q A) as [[J _]|[p [W _]]].
 - unfold PipelineLoadPaStep.result in J. rewrite Y in J. discriminate.
 - exists k,b,n,a,p. split;[exact F0|]. split;[exact A|]. split;[exact T|]. split;[exact W|].
   pose proof (StqFastTypeQNoA.plain _ _ _ _ (DutEdge.previous _ _ _ _ L) N) as NA.
   assert (NK:StqFastTypeQPlain.no_atomic s k) by (intros m u V;apply NA;destruct F0;lia).
   rewrite <-Z. apply (returned _ _ _ _ _ _ _ _ _ _ P NK Q A W).
   rewrite Z. exact (D p W).
Qed.
Theorem origin : supplied -> PipelineLoadPayload.origin env s j.
Proof.
 intro R. exact (PipelineLoadPaReport.origin _ _ _ _ L E N F I K S0 (issued R)).
Qed.
End Report.
End PipelineLoadPaRoute.
