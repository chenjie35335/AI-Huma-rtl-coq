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
From Huma Require Import HumaDutReadRoute HumaDutArbKill HumaDivControl.
From Huma Require Import HumaDutExDiv HumaDiv HumaDutArbBus.
From Huma Require Import HumaDivStep HumaDutExDivSign HumaDutStqWrite.
From Huma Require Import HumaDutExDivStep.
From Huma Require Import HumaDutExDivClock.
From Huma Require Import HumaDutExDivLoad.
From Huma Require Import HumaDutExDivTag.
From Huma Require Import HumaDutExDivPayload.
From Huma Require Import HumaDutExDivTrans HumaDutExDivWin HumaDutExDivBus HumaDutExDivRoute
 HumaDutArbResults.
From Huma Require Import HumaDutExDivTrace HumaDutExDivMode HumaDutExDivFinal HumaDutNpcDeepLdIqLong HumaDutWbRobRetained.
Module PipelineDivideLog.
Import ExDiv ExDivSign ExDivTrans ExDivTrace.
Section Witness.
Variables (init:State) (env:nat->State) (s:nat->IFF).
Variable z:unit_desc.
Hypothesis Cert:certified z.
Lemma push q : DutTrace.legal init env s (S q) ->
 log env s z (S q) =
 if (rst env q && flag (fst(s q)) (id (accept (ctl z))))
 then ExDivTag.request (fst(s q)) (pins z) (labels z)::log env s z q
 else log env s z q.
Proof.
 intro L. destruct (timing _ _ _ _ L) as (d&H&U&R&Reset).
 pose proof (proj1 (proj2 (control _ _ H _ _ _ (DC.issue (ExDivTrace.drive env s z q))
    (DC.saved (ExDivTrace.state s z q)) (DC.data (ExDivTrace.state s z q)) (proj1 Cert) U Reset))) as E.
 change (flag (fst(s q)) (id (accept (ctl z)))=DC.accept (ExDivTrace.state s z q) (ExDivTrace.drive env s z q)) in E.
 rewrite E. reflexivity.
Qed.
Lemma latest p q : DutTrace.legal init env s p -> (q<p)%nat ->
 rst env q=true -> NpcDeepLdIqLong.admitted s p q (ctl z) ->
 exists older,log env s z p=ExDivTag.request (fst(s q)) (pins z) (labels z)::older.
Proof.
 induction p as [|p IH];[lia|]. intros L P Y [A K]. rewrite (push p L).
 destruct (Nat.eq_dec q p) as [->|NE].
 - rewrite Y,A. eexists;reflexivity.
 - rewrite (K p ltac:(lia)),andb_false_r. apply IH;try assumption;[exact (DutEdge.previous _ _ _ _ L)|lia|].
   split;[exact A|]. intros v V;apply K;lia.
Qed.
End Witness.
Theorem result init env s p q b :
 ExDivFinal.selected b -> DutTrace.legal init env s (S p) -> (q<p)%nat ->
 let z:=unit_inst b in
 rst env q=true -> NpcDeepLdIqLong.admitted s p q (ctl z) ->
 sel (fst(s p)) (done (ctl z))=true ->
 let u:=ExDivTag.request (fst(s q)) (pins z) (labels z) in
 selected_tag (fst(s p)) (bus_port b)=DC.destination u /\
 word (fst(s p)) (out_key b)=DC.expected u.
Proof.
 intros Sel L P z R A D u.
 assert (C:certified z) by (unfold z;destruct Sel as [->| ->];[exact ExDivTrans.checked0|exact ExDivTrans.checked1]).
 destruct (latest _ _ _ _ C p q (DutEdge.previous _ _ _ _ L) P R A) as [xs X].
 destruct (ExDivFinal.writeback _ _ _ _ _ Sel L ltac:(lia) D) as (a & older & Y & _ & T & E & _).
 fold z in Y. rewrite X in Y. injection Y as Y _ . subst a. exact (conj T E).
Qed.
End PipelineDivideLog.
