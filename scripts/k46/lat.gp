T(name,M,q)={my(b=vector(25,i,q)~, H=mathnf(M), r=matrank(M), y=matsolve(H~*H,H~*b)); \
 print(name," rank=",r," det(HNF)=",matdet(H~*H)," ; sol. razionale nel reticolo: ", if(denominator(content(y))==1 && H*y==b,"intera: nessuna ostruzione","NON intera: ostruzione reticolare"));}
