from pathlib import Path
s=Path('suffix_all.cpp').read_text()
i=s.index('      if(u){\n        B[')
s=s[:i]+'''      if(u)B[rank5(k,a,b,x,rem)][newtag]+=v*u;'''+s[s.index('\n     }\n    }\n   }\n   for(int k=',i):]
a=s.index('  if(j<10)continue;')
s=s[:a]+'''
  if(j==0)continue;
  for(int k=0;k<=q;k++){
    R price[6][30]={};
    for(int x=0;x<=q-k;x++)for(int y=0;y<=q-k-x;y++)for(int z=0;z<=q-k-x-y;z++){
      int l=q-k-x-y-z;
      for(int tag=0;tag<27;tag++){
        int idx=ix[k][x][y][z],tx=tag%3,ty=tag/3%3,tz=tag/9;
        R mass=A[1][0].v[idx][tag]+A[1][1].v[idx][tag];
        if(!mass)continue;
        assert((!tx||x)&&(!ty||y)&&(!tz||z));
        // Each minimal marker in a size-m cover has generation <=m-2.
        for(int m=3;m<=5;m++){
          int age=7+(m-2);
          bool ycan=age>=(ty==0?10:ty==1?9:8);
          if(l+z+y*ycan<m)continue;
          R u[30]={1},v[30]={1};int r=0,h=0;
          auto add=[&](int count,int id,bool eligible){
            auto p=eligible?u:v;
            int &n=eligible?r:h;
            for(int i=0;i<count;i++){
              R rate=(id<0?1:i==0&&id==2?8:i==0&&id==1?4:2)/2048.L;
              n++;
              for(int b=n;b>0;b--)p[b]+=rate*b*p[b-1];
            }
          };
          add(l,-1,true);add(z,tz,true);add(y,ty,ycan);add(x,tx,false);
          for(int i=0;i<=r-m;i++)for(int b=0;b<=h;b++)
            price[m][i+b]+=mass*(tx==2?2:1)*C[i+b][i]*u[m+i]*v[b];
        }
      }
    }
    for(int m=3;m<=5&&m+k<=q;m++){
      cout<<4*j+4<<" "<<u<<" "<<q<<" "<<k<<" "<<m;
      for(int i=0;i<=q-m-k;i++)cout<<" "<<price[m][i]*scale*1e6;
      cout<<"\\n";
    }
  }
 }
 return ans;
}
'''+s[s.index('int main('):]
s=s[:s.index('  for(int j=1;j<6;j++)for(int k=0;k<=q;k++){')]+''' }
}
'''
s=s.replace('int layer,int q){','int layer,int q,R scale){').replace('auto a=price(i,q);','auto a=price(i,q,scale);')
Path('unified_small_prefix.cpp').write_text(s)
