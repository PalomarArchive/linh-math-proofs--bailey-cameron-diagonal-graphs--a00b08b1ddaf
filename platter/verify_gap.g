g:=GeneratorsOfGroup(CyclicGroup(4))[1];; G:=List([0..3],k->g^k);; V2:=Tuples(G,2);; C6:=[4,0,5,1,0,1,4,2,1,5,2,3,2,4,3,0];;
Assert(0, Number(SymmetricGroup(4), p -> Size(Set([1..4], i -> G[i]*G[i^p])) = 4) = 0);
Adj2:=function(u,v) return u<>v and (u[1]=v[1] or u[2]=v[2] or ForAny(G, x->v=[x*u[1],x*u[2]])); end;;
Assert(0, ForAll(Combinations([1..16],4), S->ForAny(Combinations(S,2), e->Adj2(V2[e[1]],V2[e[2]]))) and ForAll([1..16], i->ForAll([1..16], j->not Adj2(V2[i],V2[j]) or C6[i]<>C6[j])));
W:="0342312042032031321420411432412041301302304102132401421301241342341043021034024340210213214013022304314004234031124320314312312012042031041231200143342043012034342102132134130240321304324004134123021423411402243013023024021310422431421031240314312014032031";;
Assert(0, Number(Tuples([0..3],4), u -> ForAll([1..3], s -> ForAll([1..4], p -> W[64*u[1]+16*u[2]+4*u[3]+u[4]+1] <> W[64*u[1]+16*u[2]+4*u[3]+u[4]+1 + 4^(4-p)*(((u[p]+s) mod 4)-u[p])])
  and W[64*u[1]+16*u[2]+4*u[3]+u[4]+1] <> W[64*((u[1]+s) mod 4)+16*((u[2]+s) mod 4)+4*((u[3]+s) mod 4)+((u[4]+s) mod 4)+1])) = 256);
Print("GAP VERIFIED: chi(Gamma_D(C_4,4)) <= 5 < 6 = chi(Gamma_D(C_4,2))\n"); QUIT;
