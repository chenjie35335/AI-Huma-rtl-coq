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
(* The actual MExtension multiplexers from CheckerWithAction.sv, lines
   5171-5174, 5277, 5380-5381, 5484, in the joined generated netlist. *)
From Stdlib Require Import FSets.FMapPositive.
From Huma Require Import HumaDutStqWrite HumaDutExDivStep.
From Huma Require Import HumaDutExDivZero.
From Huma Require Import HumaDutExDivShape.
From Huma Require Import HumaDutExDivSound HumaDutExDivRows HumaDutExDivTrace
 HumaDutExDivSign HumaDutExDivLoad HumaDutExDivTrans.
From Huma Require Import HumaDutExDivMode HumaDutExDivRoute HumaDutExDivBus
 HumaDutExDivRef HumaDutArbResults.
From Huma Require Import HumaDutExDivFinal HumaDutExDivRefArith HumaDutExDivRefSigned HumaDutStqWrite.
From Huma Require Import HumaDutExDivAgreement HumaDutNoWrite HumaDutResult HumaDutResultPath
 HumaDutRdPlan HumaDutRdDecode HumaDutRdLookup HumaDutLoadDecode.
Module ExDivCommit.
Import ExDiv ExDivSign ExDivTrans ExDivTrace ExDivRoute ExDivBus ExDivFinal.
Definition fn u :=
 if DC.rem_op u then (if DC.signed u then 6 else 7) else (if DC.signed u then 4 else 5).
Definition instruction inst u :=
 bitSlice inst 0 7=51 /\ bitSlice inst 25 32=1 /\ bitSlice inst 12 15=fn u.
Definition source u := Result.Normal (if DC.rem_op u then
 (if DC.signed u then Tap 62832 32 None 826 743 else Tap 64462 32 None 826 496)
 else (if DC.signed u then Tap 59562 32 None 826 742 else Tap 61188 32 None 826 495)).
Lemma prefix st inst xs ys v :
 RdLookup.lookup st inst xs=Some v -> RdLookup.lookup st inst (xs++ys)=Some v.
Proof.
 induction xs as [|x xs IH];[discriminate|]. cbn [app RdLookup.lookup].
 destruct (RdDecode.matches_word _ _);[|exact IH].
 generalize (RdPlan.extra x). intro gs. induction gs as [|[k b] tl K];[trivial|].
 destruct b,(flag st k) eqn:B;cbn [RdPlan.gates];rewrite B;auto.
Qed.
Lemma same_lookup st x y xs :
 (forall r,In r xs -> NoWrite.kind (RdPlan.key r)=NoWrite.Code \/
   NoWrite.kind (RdPlan.key r)=NoWrite.Rtype) ->
 RdDecode.pattern x NoWrite.Code=RdDecode.pattern y NoWrite.Code ->
 RdDecode.pattern x NoWrite.Rtype=RdDecode.pattern y NoWrite.Rtype ->
 RdLookup.lookup st x xs=RdLookup.lookup st y xs.
Proof.
 intros K A B. induction xs as [|r xs IH];[reflexivity|].
 cbn [RdLookup.lookup]. unfold RdDecode.matches_word.
 rewrite (IH (fun v H=> K _ (or_intror H))).
 destruct (K r (or_introl eq_refl)) as [E|E];rewrite E;[rewrite A|rewrite B];reflexivity.
Qed.
Lemma decode st inst u : instruction inst u ->
 RdLookup.source st inst=Some (source u).
Proof.
 intros (OP & F7 & F3). unfold RdLookup.source.
 rewrite <- (firstn_skipn 10 RdPlan.rows). apply prefix.
 rewrite (same_lookup _ _ (33554483 + 4096 * fn u) _).
 - unfold source,fn. destruct (DC.rem_op u),(DC.signed u);vm_compute;reflexivity.
 - intros r K. cbn [firstn RdPlan.rows In] in K.
   repeat destruct K as [<-|K];try contradiction;first [left;reflexivity|right;reflexivity].
 - cbn [RdDecode.pattern]. rewrite OP,F3. unfold fn. destruct (DC.rem_op u),(DC.signed u);vm_compute;reflexivity.
 - cbn [RdDecode.pattern]. rewrite OP,F7,F3. unfold fn. destruct (DC.rem_op u),(DC.signed u);vm_compute;reflexivity.
Qed.
Lemma answer st u : ResultPath.payload st (source u)=ref_selected st u.
Proof.
 unfold source,ref_selected. destruct (DC.rem_op u),(DC.signed u);reflexivity.
Qed.
Theorem commit_data init env snapshots s u :
 DutTrace.legal init env snapshots s ->
 let frame:=st snapshots s in
 PhysicalGuard.active frame -> LoadDecode.accepted frame=true ->
 instruction (word frame 209152) u -> ref_inputs frame u ->
 DutTrace.signal frame 100712 5 (word frame 225341) /\
 exists y, DutTrace.signal frame 99998 63 y /\
     (word frame 225341<>0 -> y mod 2^32=DC.expected u).
Proof.
 intros L frame A D I X.
 destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (ResultPath.on_trace _ _ _ _ L) as T.
 change (DutTrace.signal frame 100712 5 (ResultPath.destination frame (ResultPath.chosen frame)) /\
   exists y,DutTrace.signal frame 99998 63 y /\
    (ResultPath.destination frame (ResultPath.chosen frame)<>0 ->
      y mod 2^32=ResultPath.result_value frame (ResultPath.chosen frame))) in T.
 rewrite (RdLookup.chosen d frame H A D),(decode _ _ _ I) in T.
 cbn [ResultPath.result_value ResultPath.destination] in T.
 pose proof (ExDivAgreement.sampled u _ _ _ _ L X) as U. fold frame in U. rewrite answer,<- U in T. exact T.
Qed.
Theorem commit b init env snapshots j :
 selected b -> DutTrace.legal init env snapshots (S j) -> (0<j)%nat ->
 let z:=unit_inst b in let frame:=st snapshots j in let w:=bus_port b in
 sel frame (done (ctl z))=true ->
 exists u older, log env snapshots z j = u::older /\
   selected_tag frame w=DC.destination u /\ word frame (out_key b)=DC.expected u /\
   (permit frame w=true -> snd (DC.destination u)=true ->
     In (DC.expected u) (ArbResults.results frame (snd (fst (DC.destination u))))) /\
   (forall s, DutTrace.legal init env snapshots s ->
      let ref:=st snapshots s in
      PhysicalGuard.active ref -> LoadDecode.accepted ref=true ->
      instruction (word ref 209152) u -> ref_inputs ref u -> word ref 225341<>0 ->
      word ref 99998 mod 2^32=word frame (out_key b)).
Proof.
 intros B L J z frame w Done.
 destruct (ExDivAgreement.writeback _ _ _ _ _ B L J Done)
   as (u & older & A & _ & Tag & E & Data & _).
 exists u,older. refine (conj A (conj Tag (conj E (conj Data _)))).
 intros s Legal ref Active Dec Insn Args Nz.
 destruct (commit_data _ _ _ _ _ Legal Active Dec Insn Args) as (_ & y & [_ Val] & Good).
 fold ref in Val. unfold word at 1. rewrite Val. exact (eq_trans (Good Nz) (eq_sym E)).
Qed.
End ExDivCommit.
