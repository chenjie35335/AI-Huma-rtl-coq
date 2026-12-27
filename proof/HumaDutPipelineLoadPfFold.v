From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobMask HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained
 HumaDutSqNextEntries HumaDutCapture
 HumaDutWbRobTail0 HumaDutWbRobTail1 HumaDutWbRobTail2 HumaDutWbRobTail3 HumaDutWbRobTail4 HumaDutWbRobTail5 HumaDutWbRobTail6 HumaDutWbRobTail7.
From Huma Require Import HumaDutGprOriginCert HumaDutStqWrite.
From Huma Require Import HumaDutGprPermitPins HumaDutWbRobPending HumaDutWbRob HumaDutWbRobCapture HumaDutMatchExtract.
Import WbRobMask WbRobRest.

From Huma Require Import HumaDutResultCheck HumaDutPtwNextDrobCheck HumaDutNpcDeepLdEval HumaDutWbRobLanes.
From Huma Require Import HumaDutPipelineLoadPfCheck HumaDutPipelineLoadPfBank0 HumaDutPipelineLoadPfBank1 HumaDutPipelineLoadPfBank2 HumaDutPipelineLoadPfBank3.
From Huma Require Import HumaDutReadRoute HumaDutRobFlags HumaDutWbRobStep HumaDutLoadAddress HumaDutExLoadResponse HumaDutPipelineLoadPfRows.
From Huma Require Import HumaDutPipelineLoadPfFlags.
From Huma Require Import HumaDutPipelineLoadPfFlow.
Module PipelineLoadPfFold.
Import WbRob PipelineLoadPfCheck PipelineLoadPfFlags PipelineLoadPfFlow.
Local Notation net := (row_at cells).
Local Notation ext := (row_at inputs).
Definition clean st n:=(flag st (SqNextEntries.start (n mod 8) (n/8)+21),flag st (SqNextEntries.start (n mod 8) (n/8)+22))=(false,false).
Definition all st us:=forall u,In u us -> flag st (id(change_en u))=true -> fault st (tag u)=false.
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Hypothesis R:routed d st.
Lemma prefix k src ws ss n ts xs :
 (n<128)%nat -> WbRobStep.ready src -> chain net n k src ws ss -> incl ws winners ->
 front net ext n src ws ss ts xs=true ->
 let z:=WbRobPending.final_node src ss in
 (exists ys, PipelineLoadPfCheck.tail net ext z ts ys=true) /\
 (pf st z=(false,false) -> pf st src=(false,false)).
Proof.
 revert k src ss xs. induction ws as [|w ws IH];intros k src [|s ss] xs N A C W F;
 try contradiction;[split;[exists xs;exact F|auto]|].
 destruct xs as [|x xs];[discriminate|].
 destruct C as [(M & G & D) C]. apply andb_true_iff in F as [P K].
 destruct (IH (S k) (Next(out s)) ss xs N (width_of _ _ _ D) C (fun x I=>W x (or_intror I)) K) as [Y T].
 split;[exact Y|]. intro S0.
 exact (proj1 (step _ _ H R _ _ _ _ _ _ _ A (width_of _ _ _ M) G
   (WbRobStep.selector_width _ _ (W _ (or_introl eq_refl)) N) D P (T S0))).
Qed.
Lemma tail_path l us z xs: later net l us z -> atwidth l 7 ->
 PipelineLoadPfCheck.tail net ext (Next l) us xs=true -> pair (word st (id z))=(false,false) ->
 pf st (Next l)=(false,false) /\ all st us.
Proof.
 revert l xs. induction us as [|u us IH].
 - intros l xs -> _ _ E. split;[exact E|intros x F;contradiction].
 - intros l [|x xs] [(T&_&M&F&D) C] A B Zz;[discriminate|]. apply andb_true_iff in B as [U V].
   destruct (IH _ _ C (width_of _ _ _ D) V Zz) as [Q Y].
   destruct (step _ _ H R (Next l) (port u) _ _ _ _ _ A (width_of _ _ _ M) F T D U Q) as [P G].
   split;[exact P|intros r [<-|I];[exact G|exact (Y _ I)]].
Qed.
Theorem retained n:(n<128)%nat -> let t:=WbRobEdge.entry n in
 pair (word st (id (last7 t)))=(false,false) -> clean st n /\ all st (suffix t).
Proof.
 intros N t Safe. destruct (WbRobPending.physical _ N) as [[_ [A B]] C].
 destruct (PipelineLoadPfRows.physical _ N) as [xs V].
 unfold test in V. apply andb_true_iff in V as [J V]. rewrite andb_true_iff,!Z.eqb_eq in J. destruct J as [X Y].
 assert (W:incl (rev winners) winners) by (intros w I;now apply in_rev).
 destruct (prefix O (Start (init (WbRobPending.entry n))) _ _ _ _ _ N (conj A B) C W V) as [[ys U] K].
 destruct (WbRobEdge.physical _ N) as [E [G [T _]]].
 unfold WbRobPending.endpoint in E. rewrite E in U,K.
 destruct (tail_path _ _ _ _ T G U Safe) as [P S0].
 split;[unfold clean;rewrite <-X,<-Y;exact (K P)|exact S0].
Qed.
End Run.
End PipelineLoadPfFold.
