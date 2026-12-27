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
Module ExDivTrans.
Import ExDiv ExDivSign ExDivStep ExDivClock ExDivLoad ExDivTag ExDivPayload.
Record unit_desc := Unit { ctl:lane; path_q:path; pipe:chain; pins:issue; shadow:regs; labels:tags }.
Definition unit0 := Unit lane0 path0 chain0 issue0 regs0 tags0.
Definition unit1 := Unit lane1 path1 chain1 issue1 regs1 tags1.
Definition certified z :=
 checks (ctl z) /\ ExDivClock.valid (ctl z) (path_q z) (pipe z) /\
 ExDivLoad.valid (pins z) /\ ExDivTag.valid (ctl z) (path_q z) (labels z) /\
 ExDivPayload.valid (ctl z) (path_q z) (pipe z) (pins z) (shadow z).
Lemma checked0 : certified unit0.
Proof. exact (conj ExDiv.checked0 (conj ExDivClock.checked0 (conj ExDivLoad.checked0
   (conj ExDivTag.checked0 ExDivPayload.checked0)))). Qed.
Lemma checked1 : certified unit1.
Proof. exact (conj ExDiv.checked1 (conj ExDivClock.checked1 (conj ExDivLoad.checked1
   (conj ExDivTag.checked1 ExDivPayload.checked1)))). Qed.
Definition view st z := project st (ctl z) (path_q z).
Definition input_at_unit st z r := ExDiv.drive st (ctl z) r (request st (pins z) (labels z)).
Definition rv32 st z := sel st (accept (ctl z))=true -> sel st (halfop (pins z))=false.
Definition full st z := DC.busy (view st z) = true -> sel st (is_half (path_q z))=false.
Section Circuit.
Variables d st after:State.
Hypotheses (H:observed d st) (U:DutEdge.updates d st after) (R:routed d st).
Lemma inactive c p k i f t :
 ExDivPayload.valid c p k i f -> ExDivTag.valid c p t -> ExDivLoad.valid i ->
 rd d st 2=value 1 1 -> sel st (accept c)=false ->
 pair st k = data st p /\ saved after p = saved st p /\ y st k = DC.dvs (saved after p) /\
 sel after (is_half p) = sel st (is_half p).
Proof.
 intros (A & D & R0 & Q0 & M & N & V & O & X & Q & Y & Z0 & S) T
  (F & Wo & _ & (_ & _ & _ & NA & _ & _ & LM) & (_ & _ & _ & _ & _ & _ & RM)
    & _ & _ & _ & _ & NQ) Reset Idle.
 pose proof (value_mux _ _ H _ _ _ _ 0 A R0 X (conj (ltac:(lia):0<=0<2^32) eq_refl)) as SX.
 pose proof (value_mux _ _ H _ _ _ _ _ A Q0 Q
    (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ LM))) as SQ.
 pose proof (value_mux _ _ H _ _ _ _ _ A D Y
    (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ RM))) as SY.
 destruct (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ Y)) as [W E].
 pose proof (capture_reset d st H after true _ _ _ _ _ U Reset S Z0 ltac:(lia) W E) as SD.
 change (value32 after (divisor p)=value32 st (y0 k)) in SD.
 pose proof (bit_ff _ _ _ H U Reset _ _ _ _ (want_rem st i) A M
   (read_bit _ _ H _ _ 1 F ltac:(lia) ltac:(lia))) as SR.
 pose proof (bit_ff _ _ _ H U Reset _ _ _ _ _ A N (tap_bit _ _ H _ _ _ (width_of _ _ _ NA))) as SN.
 pose proof (bit_ff _ _ _ H U Reset _ _ _ _ _ A V (tap_bit _ _ H _ _ _ (width_of _ _ _ NQ))) as SV.
 pose proof (bit_ff _ _ _ H U Reset _ _ _ _ _ A O (tap_bit _ _ H _ _ _ Wo)) as SO.
 pose proof (tags_capture _ _ _ H U R Reset _ _ _ T) as ST.
 rewrite Idle in SX,SQ,SY,SR,SN,SV,SO,ST.
 split.
 { change ((value32 st (x0 k),value32 st (q0 k))=data st p). rewrite SX,SQ;reflexivity. }
 split.
 { change (DC.Payload (DC.dest (saved after p)) (value32 after (divisor p))
      (sel after (is_rem p)) (sel after (nr p)) (sel after (nq p)) = saved st p).
   rewrite ST,SD,SY,SR,SN,SV;reflexivity. }
 split;[symmetry;exact SD|exact SO].
Qed.
Lemma trans z r : certified z -> rd d st 2=value 1 (Z.b2z r) -> (r=true -> rv32 st z) ->
 let s:=view st z in let a:=input_at_unit st z r in
 DC.valid (DC.issue a) /\ DC.trans s a (view after z) /\
 (full st z -> full after z).
Proof.
 destruct z as [c p k i f t]. unfold certified,view,input_at_unit,rv32,full.
 cbn [ctl path_q pipe pins shadow labels].
 intros (C & K & I & T & W) Reset Full. set (s:=project st c p). set (a:=ExDiv.drive st c r (request st i t)).
 destruct (control _ _ H c after r (request st i t) (saved st p) (data st p)
    C U Reset) as (_ & AC & RU & BS & CT).
 split.
 { destruct I as (_ & _ & _ & [L _] & [J _] & _).
   exact (conj (proj1 (PhysicalPc.get _ _ H _ _ _ _ L)) (proj1 (PhysicalPc.get _ _ H _ _ _ _ J))). }
 change (sel st (accept c)=DC.accept s a) in AC.
 change (sel st (run c)=DC.advance s a) in RU.
 change (DC.busy (project after c p)= (r && DC.busy_d s a)) in BS.
 change (DC.cnt (project after c p)=(if r then DC.cnt_d s a else 0%nat)) in CT.
 destruct r.
 2: { split;[exact BS|]. intros _ G. change (DC.busy (project after c p)=true) in G. rewrite BS in G. discriminate. }
 pose proof (clock _ _ H _ _ _ after K U Reset) as Edge.
 assert (L:pair st k=DC.in_data s a /\ saved after p=DC.payload_d s a /\ y st k=DC.dvs (saved after p) /\
    sel after (is_half p)=(if DC.accept s a then false else sel st (is_half p))).
 { unfold DC.in_data,DC.payload_d. rewrite <- AC.
   destruct (sel st (accept c)) eqn:E.
   - destruct (payload _ _ _ H U R Reset _ _ _ _ _ _ W T I (Full eq_refl eq_refl)) as (_ & O).
     rewrite E in O. exact O.
   - exact (inactive _ _ _ _ _ _ W T I Reset E). }
 destruct L as (Pair & Save & Y & Word).
 split.
 - unfold DC.trans. change (DC.rst_n a) with true.
   split;[exact BS|]. split;[exact CT|]. split;[exact Save|].
   rewrite AC,RU,Y,Save,Pair in Edge. exact Edge.
 - intros G B. change (sel after (is_half p)=false). change (DC.busy (project after c p)=true) in B. rewrite Word. destruct (DC.accept s a) eqn:E;[reflexivity|].
   apply G. rewrite BS in B. unfold DC.busy_d,DC.live in B. rewrite E in B.
   change (DC.busy s=true). destruct (DC.busy s);[reflexivity|discriminate].
Qed.
End Circuit.
End ExDivTrans.
