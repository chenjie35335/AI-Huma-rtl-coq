From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import LoadLogic ReadZero.

From Huma Require Import HumaDutNpcDeepLdAg HumaDutNpcDeepLdDeferPort HumaDutNpcDeepLdIqMemory
 HumaDutExLoadArray HumaDutStateNextProducer HumaDutBus HumaDutCsrPathIqLoadTag.
From Huma Require Import HumaDutNpcDeepPartSource HumaDutExLoadMux HumaDutExLoadPaths HumaDutExLoadPackets HumaDutExLoadResponse HumaDutExLoadReplay HumaDutExLoadFinal HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutStqWrite HumaDutReadZero HumaDutStq.
Module CsrPathIqLoadRead.
Import Bus ReadZero ExLoadMux SqNextSensors.
Definition together (pair:ExLoadMux.channel*ExLoadReplay.origin):=let ' (c,e):=pair in
 (exists r,In r ports /\ id (ld c)=Stq.id (grant r) /\
 (forall st,pick st 7 (ExLoadResponse.number (fst (fst e)))=SqNextSignals.rob_tag st r) /\
 (forall st,pick st 7 (ExLoadResponse.preg (fst (fst e)))=bitSlice (word st (Stq.id (packet r))) 138 145)) /\
 secondary (rob c)=ExLoadResponse.number (snd (fst e)).
Lemma connected c e: In (c,e) (List.combine ExLoadPaths.channels ExLoadFinal.sources) -> together (c,e).
Proof.
 refine (proj1 (Forall_forall together _) _ (c,e)).
 constructor;[split;[|reflexivity]; eexists;split;[left;reflexivity|split;[reflexivity|split;reflexivity]]|].
 constructor;[split;[|reflexivity]; eexists;split;[right;left;reflexivity|split;[reflexivity|split;reflexivity]]|].
 constructor;[split;[|reflexivity]; eexists;split;[right;right;left;reflexivity|split;[reflexivity|split;reflexivity]]|].
 constructor;[split;[|reflexivity]; eexists;split;[right;right;right;left;reflexivity|split;[reflexivity|split;reflexivity]]|].
 constructor.
Qed.
Lemma trace init env s j n a z :
 DutTrace.legal init env s j -> StateNextProducer.mem_result (fst(s j)) n a z ->
 (exists q,0<=q<64 /\ NpcDeepLdAg.sent (fst(s j)) q=true /\ LdOwnerRead.index (fst(s j)) q=Z.of_nat n /\ CsrPathIqLoadTag.destination (fst(s j)) q=a) \/ NpcDeepPartSource.read_sc (fst(s j)) n.
Proof.
 intros L (c&e&p&M&_&Y&_&U&X&_).
 destruct (connected _ _ M) as [[r [I [G [J T]]]] Q].
 assert (W:pick (fst(s j)) 7 (ExLoadResponse.number p)=Z.of_nat n).
 { rewrite <-X,Z2Nat.id;[reflexivity|].
   unfold pick. destruct (Bus.offset _) as [o|] eqn:Off.
   - exact (proj1 (bitSlice_bounds o (o+7) _)).
   - unfold ExLoadResponse.number,ExLoadResponse.part in Off. destruct (ExLoadResponse.is_load p);discriminate. }
 unfold ExLoadPackets.route in Y.
 destruct (flag (fst(s j)) (id (ld c))) eqn:E.
 - inversion Y;subst p. left. destruct (LdOwnerLive.read_port _ _ _ _ _ L I) as (q&D&B&Z&_).
   exists q. split;[exact B|]. split.
   + destruct (Frame.at_edge _ _ _ _ L) as [d H].
     exact (NpcDeepLdIqMemory.sent _ _ _ _ H I D ltac:(unfold StqWrite.flag_of;rewrite <-G;exact E)).
   + split;[rewrite <-Z,<-J;exact W|]. rewrite <-U,T,(NpcDeepLdDeferPort.read _ _ _ _ _ _ L D).
     symmetry. pose proof (ExLoadArray.fields _ B) as F.
     unfold ExLoadArray.layout in F. rewrite !andb_true_iff in F.
     exact (ExLoadArray.field_value _ _ 138 2 7 7 B ltac:(tauto) ltac:(lia) ltac:(lia)).
 - destruct (flag (fst(s j)) (id (sc c))) eqn:F;[|discriminate].
   inversion Y;subst p. right. exists c. split;[exact (in_combine_l _ _ _ _ M)|].
   split;[exact E|]. split;[exact F|]. rewrite Q. exact W.
Qed.
End CsrPathIqLoadRead.
